import org.kie.api.KieBase; import org.kie.api.definition.type.FactType; import org.kie.api.runtime.KieSession; import org.kie.internal.utils.KieHelper; import org.kie.api.io.ResourceType;
public class DroolsNotExists { public static void main(String[] a) throws Exception {
  String drl = "package t;\nglobal java.util.List log;\ndeclare P x : String end\nrule \"R\" when not P() then log.add(\"fired\"); end\n";
  KieBase kb = new KieHelper().addContent(drl, ResourceType.DRL).build(); KieSession s = kb.newKieSession();
  java.util.List<String> log = new java.util.ArrayList<>(); s.setGlobal("log", log);
  FactType P = kb.getFactType("t", "P"); Object p = P.newInstance(); P.set(p, "x", "john"); s.insert(p); s.fireAllRules();
  System.out.println("Drools 7.74.1: rule with 'not P()' over {P(john)} fired " + log.size() + " time(s)"); } }
