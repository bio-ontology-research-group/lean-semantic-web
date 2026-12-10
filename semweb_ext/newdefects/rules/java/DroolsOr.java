import org.kie.api.KieBase;
import org.kie.api.definition.type.FactType;
import org.kie.api.runtime.KieSession;
import org.kie.internal.utils.KieHelper;
import org.kie.api.io.ResourceType;

/** PRD O3: one rule with an Or condition vs. the two split rules of RIF-PRD 4.2.2; both p(a) and q(a) hold. */
public class DroolsOr {
  public static void main(String[] a) throws Exception {
    String drl = "package t;\n"
      + "global java.util.List log;\n"
      + "declare P x : String end\n"
      + "declare Q x : String end\n"
      + "rule \"R-or\" when ( P($x : x) or Q($x : x) ) then log.add(\"or:\" + $x); end\n"
      + "rule \"R-split-1\" when P($x : x) then log.add(\"split:\" + $x); end\n"
      + "rule \"R-split-2\" when Q($x : x) then log.add(\"split:\" + $x); end\n";
    KieBase kb = new KieHelper().addContent(drl, ResourceType.DRL).build();
    KieSession s = kb.newKieSession();
    java.util.List<String> log = new java.util.ArrayList<>();
    s.setGlobal("log", log);
    FactType P = kb.getFactType("t", "P"), Q = kb.getFactType("t", "Q");
    Object p = P.newInstance(); P.set(p, "x", "a"); s.insert(p);
    Object q = Q.newInstance(); Q.set(q, "x", "a"); s.insert(q);
    s.fireAllRules();
    long or = log.stream().filter(x -> x.startsWith("or:")).count(), sp = log.stream().filter(x -> x.startsWith("split:")).count();
    System.out.println("Drools 7.74.1: single rule with 'or' fired " + or + " time(s); the two split rules fired " + sp + " time(s) in total");
  }
}
