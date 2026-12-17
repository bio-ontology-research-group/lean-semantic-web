import org.eclipse.rdf4j.repository.sail.SailRepository; import org.eclipse.rdf4j.repository.*; import org.eclipse.rdf4j.sail.memory.MemoryStore;
import org.eclipse.rdf4j.sail.inferencer.fc.SchemaCachingRDFSInferencer; import org.eclipse.rdf4j.query.*; import org.eclipse.rdf4j.rio.*;
import java.io.*;
public class R4Ent { public static void main(String[] a) throws Exception {
  for (String regime : new String[]{"simple", "rdfs"}) {
    SailRepository repo = new SailRepository(regime.equals("simple") ? new MemoryStore() : new SchemaCachingRDFSInferencer(new MemoryStore()));
    repo.init();
    try (RepositoryConnection c = repo.getConnection()) {
      try { c.add(new File(a[0]), "http://example.org/", RDFFormat.TURTLE); } catch (Throwable t) { System.out.println("LOAD ERROR " + String.valueOf(t.getMessage()).split("\n")[0]); }
      System.out.println("[" + regime + "] triples loaded: " + c.size());
      for (int i = 1; i < a.length; i++) {
        String q = new String(java.nio.file.Files.readAllBytes(java.nio.file.Paths.get(a[i])));
        StringBuilder sb = new StringBuilder();
        try (TupleQueryResult r = c.prepareTupleQuery(q).evaluate()) { while (r.hasNext()) sb.append(r.next().getValue("x")).append(" "); }
        catch (Throwable t) { sb.append("ERROR " + String.valueOf(t.getMessage()).split("\n")[0]); }
        System.out.println(new File(a[i]).getName() + " [" + regime + "]: { " + sb + "}");
      }
    }
    repo.shutDown();
  }
}}
