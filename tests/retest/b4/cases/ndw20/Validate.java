import org.apache.jena.rdf.model.*;
import org.apache.jena.reasoner.*;
import org.apache.jena.reasoner.rulesys.*;
import org.apache.jena.vocabulary.ReasonerVocabulary;
import org.apache.jena.riot.RDFDataMgr;
import java.util.*;
public class Validate {
  public static void main(String[] a) throws Exception {
    for (String f : a) {
      Model m = RDFDataMgr.loadModel(f);
      System.out.println("== " + f);
      Map<String,Reasoner> rs = new LinkedHashMap<>();
      rs.put("RDFS", ReasonerRegistry.getRDFSReasoner());
      rs.put("OWL-Mini", ReasonerRegistry.getOWLMiniReasoner());
      rs.put("OWL-Full(OWL)", ReasonerRegistry.getOWLReasoner());
      for (var e : rs.entrySet()) {
        try {
          InfModel inf = ModelFactory.createInfModel(e.getValue(), m);
          ValidityReport v = inf.validate();
          System.out.println(e.getKey() + ": valid=" + v.isValid() + " clean=" + v.isClean());
          for (Iterator<ValidityReport.Report> it = v.getReports(); it.hasNext();) System.out.println("   " + it.next());
        } catch (Throwable t) { System.out.println(e.getKey() + ": EXCEPTION " + t); }
      }
    }
  }
}
