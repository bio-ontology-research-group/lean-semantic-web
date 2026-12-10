import org.eclipse.rdf4j.repository.sail.SailRepository;
import org.eclipse.rdf4j.repository.sail.SailRepositoryConnection;
import org.eclipse.rdf4j.sail.memory.MemoryStore;
import org.eclipse.rdf4j.model.*;
import org.eclipse.rdf4j.model.impl.SimpleValueFactory;
import org.eclipse.rdf4j.model.vocabulary.XSD;
import org.eclipse.rdf4j.query.*;
import org.eclipse.rdf4j.rio.RDFFormat;
import java.io.*;
public class Rdf4jTest {
  static final String PFX="PREFIX ex: <http://example.org/> PREFIX xsd: <http://www.w3.org/2001/XMLSchema#> ";
  public static void main(String[] a) throws Exception {
    SailRepository repo=new SailRepository(new MemoryStore()); repo.init();
    try(SailRepositoryConnection c=repo.getConnection()){
      ValueFactory vf=SimpleValueFactory.getInstance();
      Literal l=vf.createLiteral("01", XSD.INTEGER);
      System.out.println("created literal: "+l+"  equals "+vf.createLiteral("1",XSD.INTEGER)+": "+l.equals(vf.createLiteral("1",XSD.INTEGER)));
      c.add(vf.createIRI("http://example.org/s"), vf.createIRI("http://example.org/p"), l);
      try(var it=c.getStatements(null,null,null)){ it.forEach(s->System.out.println("stored (programmatic): "+s.getObject())); }
      c.clear();
      c.add(new FileReader("data.ttl"), "http://example.org/", RDFFormat.TURTLE);
      try(var it=c.getStatements(null,null,null)){ it.forEach(s->System.out.println("stored (Turtle parse): "+s.getObject())); }
      c.clear();
      c.add(vf.createIRI("http://example.org/s"), vf.createIRI("http://example.org/p"), l);
      String[][] qs={{"pattern ex:s ex:p 1","ASK{ex:s ex:p 1}"},{"pattern \"1\"^^xsd:integer","ASK{ex:s ex:p \"1\"^^xsd:integer}"},{"pattern \"01\"^^xsd:integer","ASK{ex:s ex:p \"01\"^^xsd:integer}"},{"FILTER(?x=1)","ASK{ex:s ex:p ?x FILTER(?x=1)}"},{"FILTER(sameTerm(?x,1))","ASK{ex:s ex:p ?x FILTER(sameTerm(?x,1))}"},{"VALUES ?x {1}","ASK{VALUES ?x {1} ex:s ex:p ?x}"}};
      for(String[] q: qs) System.out.println("   RDF4J SPARQL "+q[0]+" -> "+c.prepareBooleanQuery(PFX+q[1]).evaluate());
      // CONSTRUCT-as-rule then materialise
      var gq=c.prepareGraphQuery(PFX+"CONSTRUCT{?x ex:q ex:yes} WHERE{?x ex:p \"1\"^^xsd:integer}");
      int n=0; try(var r=gq.evaluate()){ while(r.hasNext()){r.next();n++;} } System.out.println("   RDF4J CONSTRUCT-rule with \"1\"^^xsd:integer derives "+n+" triple(s)");
    }
  }
}
