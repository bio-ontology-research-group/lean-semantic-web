// Runs Jena's RDFS reasoner (levels full, default, simple) on a Turtle file and evaluates a SPARQL query.
import org.apache.jena.rdf.model.*;
import org.apache.jena.reasoner.*;
import org.apache.jena.reasoner.rulesys.*;
import org.apache.jena.vocabulary.ReasonerVocabulary;
import org.apache.jena.query.*;
import org.apache.jena.riot.RDFDataMgr;
public class JenaRdfs {
  public static void main(String[] a) {
    System.out.println("Jena " + org.apache.jena.Jena.VERSION);
    for (String level : new String[]{"full","default","simple"}) {
      Model data = RDFDataMgr.loadModel(a[0]);
      Resource conf = ModelFactory.createDefaultModel().createResource()
         .addProperty(ReasonerVocabulary.PROPsetRDFSLevel, level);
      Reasoner r = RDFSRuleReasonerFactory.theInstance().create(conf);
      InfModel inf = ModelFactory.createInfModel(r, data);
      System.out.println("== RDFS level " + level);
      try (QueryExecution qe = QueryExecutionFactory.create(QueryFactory.read(a[1]), inf)) {
        if (qe.getQuery().isAskType()) System.out.println("ASK " + qe.execAsk());
        else ResultSetFormatter.out(System.out, qe.execSelect());
      }
    }
    // Plain (no reasoning) ASK, for the simple-entailment tests
    try (QueryExecution qe = QueryExecutionFactory.create(QueryFactory.read(a[1]), RDFDataMgr.loadModel(a[0]))) {
      System.out.println("== no reasoner");
      if (qe.getQuery().isAskType()) System.out.println("ASK " + qe.execAsk());
      else ResultSetFormatter.out(System.out, qe.execSelect());
    }
  }
}
