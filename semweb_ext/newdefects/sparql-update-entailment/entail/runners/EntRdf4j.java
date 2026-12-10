import org.eclipse.rdf4j.repository.sail.SailRepository; import org.eclipse.rdf4j.repository.RepositoryConnection;
import org.eclipse.rdf4j.sail.memory.MemoryStore; import org.eclipse.rdf4j.sail.inferencer.fc.SchemaCachingRDFSInferencer;
import org.eclipse.rdf4j.query.*; import java.util.*;
public class EntRdf4j {
  static void q(RepositoryConnection c, String name, String q) {
    TupleQueryResult res = c.prepareTupleQuery(q).evaluate(); List<String> rows = new ArrayList<>();
    while (res.hasNext()) { BindingSet bs = res.next(); StringBuilder b = new StringBuilder(); for (String n : res.getBindingNames()) b.append(n+"="+bs.getValue(n)+" "); rows.add(b.toString().trim()); }
    Collections.sort(rows); System.out.println("["+name+"] rows="+rows.size()); for (String r : rows) System.out.println("   "+r);
  }
  public static void main(String[] a) {
    String P = "PREFIX rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> PREFIX rdfs: <http://www.w3.org/2000/01/rdf-schema#> ";
    for (String kind : new String[]{"SchemaCachingRDFSInferencer","PlainMemoryStore"}) {
      SailRepository r = new SailRepository(kind.startsWith("Schema") ? new SchemaCachingRDFSInferencer(new MemoryStore()) : new MemoryStore()); r.init();
      System.out.println("==== RDF4J " + kind + ", empty graph");
      try (RepositoryConnection c = r.getConnection()) {
        q(c, "O4 ?x a rdf:Property", P+"SELECT ?x WHERE { ?x rdf:type rdf:Property }");
        q(c, "O5 rdf:type rdf:type ?o", P+"SELECT ?o WHERE { rdf:type rdf:type ?o }");
        q(c, "O5 ?x rdfs:domain ?y", P+"SELECT ?x ?y WHERE { ?x rdfs:domain ?y }");
      }
      r.shutDown();
    }
  }
}
