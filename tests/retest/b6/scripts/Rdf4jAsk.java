import org.eclipse.rdf4j.repository.sail.SailRepository; import org.eclipse.rdf4j.repository.*; import org.eclipse.rdf4j.sail.memory.MemoryStore;
import org.eclipse.rdf4j.rio.RDFFormat; import org.eclipse.rdf4j.query.*; import java.io.File; import java.nio.file.*;
public class Rdf4jAsk { public static void main(String[] a) throws Exception {
  String q = Files.readString(Path.of(a[1])); SailRepository repo = new SailRepository(new MemoryStore());
  try (RepositoryConnection c = repo.getConnection()) { c.add(new File(a[0]), "http://example.org/", RDFFormat.TURTLE);
    Query qq = c.prepareQuery(QueryLanguage.SPARQL, q);
    if (qq instanceof BooleanQuery) System.out.println("ASK " + ((BooleanQuery) qq).evaluate()); else System.out.println(qq.getClass()); }
  repo.shutDown(); } }
