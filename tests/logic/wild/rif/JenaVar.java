import org.apache.jena.rdf.model.*; import org.apache.jena.reasoner.rulesys.*; import org.apache.jena.riot.RDFDataMgr; import org.apache.jena.query.*; import java.util.*;
public class JenaVar { public static void main(String[] a){
 Model m=ModelFactory.createDefaultModel(); RDFDataMgr.read(m,"data2.ttl");
 String pre="@prefix ex: <http://example.org/>.\n@prefix xsd: <http://www.w3.org/2001/XMLSchema#>.\n";
 String[][] rs={{"ex:a p \"1\"^^decimal (fact \"+1\"^^decimal)","(?x ex:p '1'^^xsd:decimal)"},{"ex:b p \"1.0\"^^decimal (fact \"1\"^^integer)","(?x ex:p '1.0'^^xsd:decimal)"},{"p \"1\"^^integer (facts +1 decimal, 1 integer)","(?x ex:p '1'^^xsd:integer)"}};
 for(String[] r: rs){ GenericRuleReasoner g=new GenericRuleReasoner(Rule.parseRules(pre+"[r: "+r[1]+" -> (?x ex:q ex:yes)]")); g.setMode(GenericRuleReasoner.FORWARD_RETE);
  InfModel inf=ModelFactory.createInfModel(g,m); List<String> who=new ArrayList<>(); inf.listStatements(null,inf.createProperty("http://example.org/q"),(RDFNode)null).forEach(s->who.add(s.getSubject().getLocalName()));
  System.out.println("  Jena rule body "+r[0]+" -> fires for "+who); }
 for(String q: new String[]{"ASK{ex:a ex:p \"1\"^^xsd:decimal}","ASK{ex:b ex:p \"1.0\"^^xsd:decimal}"}) try(QueryExecution qe=QueryExecutionFactory.create("PREFIX ex: <http://example.org/> PREFIX xsd: <http://www.w3.org/2001/XMLSchema#> "+q,m)){System.out.println("  ARQ "+q+" -> "+qe.execAsk());}
}}
