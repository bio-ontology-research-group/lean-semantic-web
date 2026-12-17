import org.eclipse.rdf4j.repository.sail.SailRepository; import org.eclipse.rdf4j.repository.RepositoryConnection;
import org.eclipse.rdf4j.sail.memory.MemoryStore; import org.eclipse.rdf4j.rio.RDFFormat; import org.eclipse.rdf4j.model.*;
import java.nio.file.*; import java.io.*; import java.util.*;
// usage: RunRdf4j <data.trig|-> <update.ru>
public class RunRdf4j {
  public static void main(String[] a) throws Exception {
    SailRepository r = new SailRepository(new MemoryStore()); r.init();
    try (RepositoryConnection c = r.getConnection()) {
      if (!a[0].equals("-")) c.add(new File(a[0]), "http://e/base/", RDFFormat.TRIG);
      try { c.prepareUpdate(Files.readString(java.nio.file.Path.of(a[1]))).execute(); }
      catch (Exception e) { System.out.println("ERROR " + e.getClass().getSimpleName()+": "+String.valueOf(e.getMessage()).replace("\n"," ")); }
      List<String> q = new ArrayList<>();
      for (Statement s : c.getStatements(null,null,null,false)) q.add((s.getContext()==null?"DEFAULT":s.getContext().toString())+" "+s.getSubject()+" "+s.getPredicate()+" "+s.getObject());
      Collections.sort(q); for (String s : q) System.out.println("  "+s);
      List<String> g = new ArrayList<>(); c.getContextIDs().forEach(x -> g.add(x.toString())); Collections.sort(g);
      System.out.println("GRAPHS " + g);
    }
    r.shutDown();
  }
}
