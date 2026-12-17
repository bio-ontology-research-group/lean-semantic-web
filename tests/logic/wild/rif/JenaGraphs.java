import org.apache.jena.rdf.model.*; import org.apache.jena.graph.*; import org.apache.jena.query.*; import org.apache.jena.riot.RDFDataMgr; import org.apache.jena.sparql.util.NodeFactoryExtra; 
public class JenaGraphs { public static void main(String[] x){
 Node s=NodeFactoryExtra.parseNode("<http://example.org/s>"), p=NodeFactoryExtra.parseNode("<http://example.org/p>");
 Node l1=NodeFactoryExtra.parseNode("1"), l01=NodeFactoryExtra.parseNode("\"01\"^^<http://www.w3.org/2001/XMLSchema#integer>");
 Graph[] gs={ModelFactory.createDefaultModel().getGraph(), GraphMemFactory.createDefaultGraph(), GraphMemFactory.createDefaultGraphSameValue(), GraphMemFactory.createDefaultGraphSameTerm(), GraphMemFactory.createGraphMemForModel(), DatasetFactory.create().asDatasetGraph().getDefaultGraph()};
 for(Graph g: gs){ g.add(Triple.create(s,p,l01));
  System.out.println(String.format("%-60s find(s,p,1)=%d contains=%b", g.getClass().getName(), g.find(s,p,l1).toList().size(), g.contains(s,p,l1))); }
 // ARQ over a plain DatasetFactory.create() (DatasetGraphInMemory)
 Dataset d=DatasetFactory.create(); RDFDataMgr.read(d,"data.ttl");
 for(String q: new String[]{"ASK{ex:s ex:p 1}","ASK{ex:s ex:p ?x FILTER(?x=1)}","ASK{ex:s ex:p ?x FILTER(sameTerm(?x,1))}"}) try(QueryExecution qe=QueryExecutionFactory.create("PREFIX ex: <http://example.org/> "+q,d)){System.out.println("ARQ on DatasetFactory.create() "+q+" -> "+qe.execAsk());}
 // Jena rules over a Model backed by a term-equality graph
 for(String name: new String[]{"default Model","SameTerm-graph model"}){
   Model m= name.startsWith("default")? ModelFactory.createDefaultModel(): ModelFactory.createModelForGraph(GraphMemFactory.createDefaultGraphSameTerm());
   RDFDataMgr.read(m,"data.ttl");
   org.apache.jena.reasoner.rulesys.GenericRuleReasoner r=new org.apache.jena.reasoner.rulesys.GenericRuleReasoner(org.apache.jena.reasoner.rulesys.Rule.parseRules("@prefix ex: <http://example.org/>.\n@prefix xsd: <http://www.w3.org/2001/XMLSchema#>.\n[r: (?x ex:p '1'^^xsd:integer) -> (?x ex:q ex:yes)]"));
   InfModel inf=ModelFactory.createInfModel(r,m); System.out.println("Jena rule '1'^^xsd:integer on "+name+" ("+m.getGraph().getClass().getSimpleName()+") fires: "+inf.contains(inf.createResource("http://example.org/s"),inf.createProperty("http://example.org/q")));
 }
}}
