import org.eclipse.rdf4j.repository.sail.SailRepository;
import org.eclipse.rdf4j.repository.RepositoryConnection;
import org.eclipse.rdf4j.sail.memory.MemoryStore;
import org.eclipse.rdf4j.query.*;
import org.eclipse.rdf4j.rio.RDFFormat;
import java.nio.file.*; import java.io.*; import java.util.*;
public class Run {
  public static void main(String[] a) throws Exception {
    File[] fs = new File(a[0]).listFiles((d,n)->n.endsWith(".rq")); Arrays.sort(fs);
    for (File f : fs) {
      String b = f.getPath().substring(0, f.getPath().length()-3);
      String q = Files.readString(f.toPath());
      SailRepository r = new SailRepository(new MemoryStore()); r.init();
      try (RepositoryConnection c = r.getConnection()) {
        c.add(new File(b+".ttl"), "http://e/base/", RDFFormat.TURTLE);
        try {
          TupleQueryResult res = c.prepareTupleQuery(q).evaluate();
          List<String> names = res.getBindingNames(); List<String> rows = new ArrayList<>();
          while (res.hasNext()) { BindingSet bs = res.next(); List<String> row = new ArrayList<>();
            for (String n : names) { var v = bs.getValue(n); row.add(n+"="+(v==null?"UNBOUND":(v.isBNode()?"_:bnode":v.stringValue()))); }
            rows.add(row.toString()); }
          Collections.sort(rows);
          System.out.println(f.getName()+": vars="+names+" rows="+rows);
        } catch (Exception e) { System.out.println(f.getName()+": ERROR "+e.getClass().getSimpleName()+": "+String.valueOf(e.getMessage()).replace("\n"," ").substring(0,Math.min(200,String.valueOf(e.getMessage()).length()))); }
      }
      r.shutDown();
    }
  }
}
