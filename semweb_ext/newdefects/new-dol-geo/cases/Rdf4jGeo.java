import org.eclipse.rdf4j.repository.sail.SailRepository; import org.eclipse.rdf4j.sail.memory.MemoryStore; import org.eclipse.rdf4j.query.*; import org.eclipse.rdf4j.repository.*; import java.util.*;
public class Rdf4jGeo { public static void main(String[] a) throws Exception {
  SailRepository r = new SailRepository(new MemoryStore()); r.init();
  try (RepositoryConnection c = r.getConnection()) {
  for (var e : Q.read(a[0]).entrySet()) {
    try { TupleQuery q = c.prepareTupleQuery(e.getValue()); try (TupleQueryResult rs = q.evaluate()) {
      while (rs.hasNext()) { BindingSet s = rs.next(); StringBuilder sb=new StringBuilder();
        for (Binding b : s) sb.append(b.getName()+"="+b.getValue()+" ");
        System.out.println(e.getKey()+" :: "+(sb.length()==0?"(unbound / error)":sb)); } }
    } catch (Throwable t) { System.out.println(e.getKey()+" :: EXCEPTION "+t.getClass().getSimpleName()+": "+String.valueOf(t.getMessage()).split("\n")[0]); }
  } } r.shutDown(); } }
