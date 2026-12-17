import org.apache.jena.rdf.model.*;
import org.apache.jena.graph.*;
import org.apache.jena.query.*;
import org.apache.jena.reasoner.rulesys.*;
import org.apache.jena.riot.RDFDataMgr;
import org.apache.jena.sparql.util.NodeFactoryExtra;
import org.apache.jena.tdb2.TDB2Factory;
import org.apache.jena.vocabulary.XSD;
import java.util.*;

public class JenaTest {
  static final String EX="http://example.org/";
  static final String PFX="PREFIX ex: <http://example.org/> PREFIX xsd: <http://www.w3.org/2001/XMLSchema#> ";
  static void ask(String name, Dataset ds, String q){
    try(QueryExecution qe=QueryExecutionFactory.create(PFX+q, ds)){ System.out.println("   ARQ "+name+" -> "+qe.execAsk()); }
  }
  static void arqAll(String label, Dataset ds){
    System.out.println("["+label+"]");
    ask("pattern ex:s ex:p 1", ds, "ASK{ex:s ex:p 1}");
    ask("pattern \"1\"^^xsd:integer", ds, "ASK{ex:s ex:p \"1\"^^xsd:integer}");
    ask("pattern \"01\"^^xsd:integer", ds, "ASK{ex:s ex:p \"01\"^^xsd:integer}");
    ask("FILTER(?x=1)", ds, "ASK{ex:s ex:p ?x FILTER(?x=1)}");
    ask("FILTER(sameTerm(?x,1))", ds, "ASK{ex:s ex:p ?x FILTER(sameTerm(?x,1))}");
    ask("VALUES ?x {1}", ds, "ASK{VALUES ?x {1} ex:s ex:p ?x}");
    try(QueryExecution qe=QueryExecutionFactory.create(PFX+"SELECT ?x {ex:s ex:p ?x}", ds)){
      ResultSet rs=qe.execSelect(); while(rs.hasNext()) System.out.println("   SELECT ?x -> "+rs.next().get("x").asNode()); }
  }
  static void rules(String label, Model data, String rules){
    List<Rule> rl=Rule.parseRules(rules);
    GenericRuleReasoner r=new GenericRuleReasoner(rl); r.setMode(GenericRuleReasoner.FORWARD_RETE);
    InfModel inf=ModelFactory.createInfModel(r, data);
    boolean yes=inf.contains(inf.createResource(EX+"s"), inf.createProperty(EX+"q"), inf.createResource(EX+"yes"));
    System.out.println("   Jena rule ["+label+"] FORWARD_RETE derives ex:q ex:yes -> "+yes);
    r=new GenericRuleReasoner(rl); r.setMode(GenericRuleReasoner.BACKWARD);
    inf=ModelFactory.createInfModel(r, data);
    yes=inf.contains(inf.createResource(EX+"s"), inf.createProperty(EX+"q"), inf.createResource(EX+"yes"));
    System.out.println("   Jena rule ["+label+"] BACKWARD derives -> "+yes);
  }
  public static void main(String[] a) throws Exception {
    Model m=ModelFactory.createDefaultModel();
    RDFDataMgr.read(m,"data.ttl");
    System.out.println("Jena parse keeps lexical form: "+m.listStatements().next().getObject().asNode());
    Node lit1=NodeFactoryExtra.parseNode("\"1\"^^<"+XSD.integer.getURI()+">");
    Node lit01=NodeFactoryExtra.parseNode("\"01\"^^<"+XSD.integer.getURI()+">");
    System.out.println("Node.equals(1,01)="+lit1.equals(lit01)+"  sameValueAs="+lit1.sameValueAs(lit01));
    System.out.println("Graph.find(s,p,\"1\"^^integer) on mem graph returns "+m.getGraph().find(NodeFactoryExtra.parseNode("<"+EX+"s>"),NodeFactoryExtra.parseNode("<"+EX+"p>"),lit1).toList());
    System.out.println("Graph.contains(s,p,\"1\") on mem graph = "+m.getGraph().contains(NodeFactoryExtra.parseNode("<"+EX+"s>"),NodeFactoryExtra.parseNode("<"+EX+"p>"),lit1));
    arqAll("ARQ in-memory dataset", DatasetFactory.wrap(m));
    org.apache.jena.query.ARQ.getContext().set(org.apache.jena.query.ARQ.optimization,false);
    arqAll("ARQ in-memory dataset, optimizer OFF", DatasetFactory.wrap(m));
    org.apache.jena.query.ARQ.getContext().set(org.apache.jena.query.ARQ.optimization,true);
    Dataset tdb=TDB2Factory.createDataset();
    tdb.begin(org.apache.jena.query.ReadWrite.WRITE); tdb.getDefaultModel().add(m); tdb.commit();
    tdb.begin(org.apache.jena.query.ReadWrite.READ); arqAll("TDB2 in-memory", tdb); tdb.end();
    String pre="@prefix ex: <"+EX+">.\n@prefix xsd: <http://www.w3.org/2001/XMLSchema#>.\n";
    System.out.println("[Jena rules]");
    rules("literal in body", m, pre+"[r: (?x ex:p '1'^^xsd:integer) -> (?x ex:q ex:yes)]");
    rules("literal same spelling '01'", m, pre+"[r: (?x ex:p '01'^^xsd:integer) -> (?x ex:q ex:yes)]");
    rules("equal(?v,1) builtin", m, pre+"[r: (?x ex:p ?v) equal(?v, '1'^^xsd:integer) -> (?x ex:q ex:yes)]");
    rules("sameValueAs-style: ge/le", m, pre+"[r: (?x ex:p ?v) ge(?v,1) le(?v,1) -> (?x ex:q ex:yes)]");
  }
}
