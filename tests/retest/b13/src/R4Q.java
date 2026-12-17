import org.eclipse.rdf4j.repository.sail.SailRepository; import org.eclipse.rdf4j.repository.*; import org.eclipse.rdf4j.sail.memory.MemoryStore;
import org.eclipse.rdf4j.query.*; import org.eclipse.rdf4j.rio.*;
import java.io.*; import java.util.*;
public class R4Q { public static void main(String[] a) throws Exception {
  File dir = new File(a[0]); File[] fs = dir.listFiles((d, n) -> n.endsWith(".rq")); Arrays.sort(fs);
  for (File f : fs) {
    SailRepository repo = new SailRepository(new MemoryStore()); repo.init();
    try (RepositoryConnection c = repo.getConnection()) {
      c.add(new File(f.getPath().replace(".rq", ".ttl")), "http://example.org/", RDFFormat.TURTLE);
      String q = new String(java.nio.file.Files.readAllBytes(f.toPath()));
      List<String> rows = new ArrayList<>();
      try (TupleQueryResult r = c.prepareTupleQuery(q).evaluate()) { while (r.hasNext()) rows.add(r.next().toString()); }
      System.out.println(f.getName() + ": OK rows=" + rows.size() + " " + rows);
    } catch (Throwable t) { System.out.println(f.getName() + ": ERROR " + t.getClass().getSimpleName() + ": " + String.valueOf(t.getMessage()).split("\n")[0]); }
    repo.shutDown();
  }
}}
