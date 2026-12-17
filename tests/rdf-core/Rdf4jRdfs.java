// Runs RDF4J's SchemaCachingRDFSInferencer over a MemoryStore and evaluates a SPARQL query; also without inference.
import org.eclipse.rdf4j.repository.sail.SailRepository;
import org.eclipse.rdf4j.repository.*;
import org.eclipse.rdf4j.sail.memory.MemoryStore;
import org.eclipse.rdf4j.sail.inferencer.fc.SchemaCachingRDFSInferencer;
import org.eclipse.rdf4j.rio.RDFFormat;
import org.eclipse.rdf4j.query.*;
import java.io.File; import java.nio.file.*;
public class Rdf4jRdfs {
  public static void main(String[] a) throws Exception {
    String q = Files.readString(Path.of(a[1]));
    for (boolean inf : new boolean[]{true,false}) {
      SailRepository repo = inf ? new SailRepository(new SchemaCachingRDFSInferencer(new MemoryStore()))
                                : new SailRepository(new MemoryStore());
      try (RepositoryConnection c = repo.getConnection()) {
        c.add(new File(a[0]), "http://example.org/", RDFFormat.TURTLE);
        System.out.println("== RDF4J SchemaCachingRDFSInferencer = " + inf);
        Query qq = c.prepareQuery(QueryLanguage.SPARQL, q);
        if (qq instanceof BooleanQuery) System.out.println("ASK " + ((BooleanQuery) qq).evaluate());
        else try (TupleQueryResult r = ((TupleQuery) qq).evaluate()) {
          while (r.hasNext()) { BindingSet b = r.next(); System.out.println(b.getValue("row").stringValue() + " | " + b.getValue("present").stringValue()); }
        }
      }
      repo.shutDown();
    }
  }
}
