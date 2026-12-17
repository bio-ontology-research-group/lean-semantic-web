// usage: java JenaProbe file.ttl [micro|mini|full|rdfs] "s p o" ...  (prefixed names: ex: owl: rdf: rdfs: xsd:)
import org.apache.jena.rdf.model.*;
import org.apache.jena.reasoner.*;
import org.apache.jena.reasoner.rulesys.*;
import org.apache.jena.riot.RDFDataMgr;
import org.apache.jena.shared.PrefixMapping;
import java.util.*;
public class JenaProbe {
  public static void main(String[] a) {
    Model m = RDFDataMgr.loadModel(a[0]);
    Reasoner r = switch (a[1]) {
      case "micro" -> ReasonerRegistry.getOWLMicroReasoner();
      case "mini" -> ReasonerRegistry.getOWLMiniReasoner();
      case "rdfs" -> ReasonerRegistry.getRDFSReasoner();
      default -> ReasonerRegistry.getOWLReasoner(); };
    InfModel inf = ModelFactory.createInfModel(r, m);
    ValidityReport vr = inf.validate();
    System.out.println("reasoner=" + a[1] + " valid=" + vr.isValid() + " clean=" + vr.isClean());
    for (Iterator<ValidityReport.Report> it = vr.getReports(); it.hasNext();) { String s = it.next().toString().replace("\n"," "); System.out.println("   report: " + s.substring(0, Math.min(250, s.length()))); }
    PrefixMapping pm = PrefixMapping.Factory.create().setNsPrefixes(PrefixMapping.Standard).setNsPrefix("ex","http://example.org/");
    for (int i = 2; i < a.length; i++) {
      String[] t = a[i].split(" ");
      Resource s = inf.createResource(pm.expandPrefix(t[0])); Property p = inf.createProperty(pm.expandPrefix(t[1]));
      RDFNode o = inf.createResource(pm.expandPrefix(t[2]));
      System.out.println("   " + a[i] + ": " + inf.contains(s, p, o));
    }
  }
}
