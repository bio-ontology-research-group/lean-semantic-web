import org.eclipse.rdf4j.repository.sail.SailRepository;
import org.eclipse.rdf4j.repository.*;
import org.eclipse.rdf4j.sail.memory.MemoryStore;
import org.eclipse.rdf4j.rio.*;
import org.eclipse.rdf4j.query.*;
import org.eclipse.rdf4j.query.resultio.sparqljson.SPARQLResultsJSONWriter;
import java.io.*; import java.nio.file.*;
public class JsonRdf4j { public static void main(String[] a) throws Exception {
  SailRepository r=new SailRepository(new MemoryStore()); r.init();
  try(RepositoryConnection c=r.getConnection()){
    c.add(new File(a[0]), "http://example.org/base/", RDFFormat.TURTLE);
    String q=new String(Files.readAllBytes(Paths.get(a[1])));
    c.prepareTupleQuery(QueryLanguage.SPARQL,q).evaluate(new SPARQLResultsJSONWriter(System.out));
  } r.shutDown(); } }
