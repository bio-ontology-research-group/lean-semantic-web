import org.eclipse.rdf4j.repository.sail.SailRepository;
import org.eclipse.rdf4j.repository.*;
import org.eclipse.rdf4j.sail.memory.MemoryStore;
import org.eclipse.rdf4j.sail.inferencer.fc.SchemaCachingRDFSInferencer;
import org.eclipse.rdf4j.query.*;
import org.eclipse.rdf4j.model.*;
import org.eclipse.rdf4j.rio.RDFFormat;
import java.io.StringReader;

public class Rdf4jTest {
  static final String P = "PREFIX rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> PREFIX rdfs: <http://www.w3.org/2000/01/rdf-schema#> PREFIX xsd: <http://www.w3.org/2001/XMLSchema#> PREFIX ex: <http://example.org/> ";
  static void q(String name, RepositoryConnection c, String qs, boolean infer) {
    try (TupleQueryResult r = c.prepareTupleQuery(P+qs).evaluate()) {
      StringBuilder sb=new StringBuilder(); int n=0;
      while (r.hasNext()) { BindingSet b=r.next(); if(n<8) sb.append("   ").append(b).append("\n"); n++; }
      System.out.println("["+name+"] rows="+n+"\n"+sb);
    }
  }
  public static void main(String[] a) throws Exception {
    System.out.println("RDF4J 5.1.3");
    for (boolean inf : new boolean[]{false,true}) {
      System.out.println("==== RDFS inferencer = "+inf);
      SailRepository repo = new SailRepository(inf ? new SchemaCachingRDFSInferencer(new MemoryStore()) : new MemoryStore());
      try (RepositoryConnection c = repo.getConnection()) {
        q("bnode-prop-empty", c, "SELECT * WHERE { [] rdf:type rdf:Property }", inf);
        q("count-bnode-prop-empty", c, "SELECT (COUNT(*) AS ?c) WHERE { [] rdf:type rdf:Property }", inf);
        q("count-bnode-res-empty", c, "SELECT (COUNT(*) AS ?c) WHERE { [] rdf:type rdfs:Resource }", inf);
        c.add(new StringReader("@prefix ex: <http://example.org/> . @prefix xsd: <http://www.w3.org/2001/XMLSchema#> . ex:s ex:p \"0100\"^^xsd:integer, \"100\"^^xsd:decimal, \"1.0\"^^xsd:double, \"+1\"^^xsd:integer ."), "", RDFFormat.TURTLE);
        q("lits", c, "SELECT ?x WHERE { ex:s ex:p ?x }", inf);
        q("lit-by-value", c, "SELECT ?x WHERE { ex:s ex:p 100 }", inf);
        q("count-bnode-obj", c, "SELECT (COUNT(*) AS ?c) WHERE { ex:s ex:p [] }", inf);
      }
      repo.shutDown();
    }
    SailRepository repo = new SailRepository(new MemoryStore());
    try (RepositoryConnection c = repo.getConnection()) {
      c.add(new StringReader("@prefix ex: <http://example.org/> . ex:a ex:p 1 . ex:b ex:p 1 ."), "", RDFFormat.TURTLE);
      c.prepareUpdate(P+"INSERT { _:x ex:q ?v } WHERE { { SELECT ?v { ?s ex:p ?v } } }").execute();
      c.prepareUpdate(P+"INSERT { ex:k ex:r [] } WHERE { ?s ex:p ?v }").execute();
      c.prepareUpdate(P+"INSERT { ex:k ex:t [] } WHERE { { SELECT DISTINCT ?v WHERE { ?s ex:p ?v } } UNION { SELECT DISTINCT ?v WHERE { ?s ex:p ?v } } }").execute();
      try (RepositoryResult<Statement> r = c.getStatements(null,null,null)) { while (r.hasNext()) System.out.println("SE4 "+r.next()); }
    }
  }
}
