import org.apache.jena.ontology.*;
import org.apache.jena.query.*;
import org.apache.jena.rdf.model.*;
import openllet.jena.PelletReasonerFactory;
import openllet.query.sparqldl.jena.SparqlDLExecutionFactory;
import java.nio.file.*;

/** Usage: OpenlletQuery <ontology.rdf> <query.rq> [treatAllVarsDistinguished] ; runs the query with Openllet's SPARQL-DL engine. */
public class OpenlletQuery {
  public static void main(String[] a) throws Exception {
    if (a.length > 2) openllet.core.OpenlletOptions.TREAT_ALL_VARS_DISTINGUISHED = Boolean.parseBoolean(a[2]);
    System.out.println("TREAT_ALL_VARS_DISTINGUISHED=" + openllet.core.OpenlletOptions.TREAT_ALL_VARS_DISTINGUISHED);
    OntModel model = ModelFactory.createOntologyModel(PelletReasonerFactory.THE_SPEC);
    model.read(Paths.get(a[0]).toUri().toString());
    Query q = QueryFactory.create(new String(Files.readAllBytes(Paths.get(a[1]))));
    try (QueryExecution qe = SparqlDLExecutionFactory.create(q, model)) {
      if (q.isAskType()) System.out.println("ASK -> " + qe.execAsk());
      else { ResultSet rs = qe.execSelect(); int n = 0;
        while (rs.hasNext()) { System.out.println("  row: " + rs.next()); n++; }
        System.out.println("SELECT rows=" + n); }
    }
  }
}
