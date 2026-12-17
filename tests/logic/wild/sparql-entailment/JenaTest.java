import org.apache.jena.rdf.model.*;
import org.apache.jena.reasoner.*;
import org.apache.jena.query.*;
import org.apache.jena.update.*;
import org.apache.jena.vocabulary.*;
import org.apache.jena.sparql.core.DatasetGraphFactory;
import java.io.StringReader;

public class JenaTest {
  static void q(String name, Model m, String qs) {
    try (QueryExecution qe = QueryExecutionFactory.create(qs, m)) {
      ResultSet rs = qe.execSelect();
      StringBuilder sb = new StringBuilder(); int n=0;
      while (rs.hasNext() && n<50) { QuerySolution s = rs.next(); sb.append("   ").append(s).append("\n"); n++; }
      System.out.println("["+name+"] rows="+n+(rs.hasNext()?"+":"")+"\n"+sb);
    }
  }
  public static void main(String[] a) throws Exception {
    String P = "PREFIX rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> PREFIX rdfs: <http://www.w3.org/2000/01/rdf-schema#> PREFIX xsd: <http://www.w3.org/2001/XMLSchema#> PREFIX ex: <http://example.org/> PREFIX owl: <http://www.w3.org/2002/07/owl#> ";
    org.apache.jena.sys.JenaSystem.init(); System.out.println("Jena "+org.apache.jena.Jena.VERSION);
    String[] regs = {"RDFS","RDFS-FULL","OWL-MICRO","OWL-FULL"};
    for (String r : regs) {
      Reasoner rs = r.equals("RDFS")? ReasonerRegistry.getRDFSReasoner() :
        r.equals("RDFS-FULL") ? ReasonerRegistry.getRDFSReasoner() :
        r.equals("OWL-MICRO") ? ReasonerRegistry.getOWLMicroReasoner() : ReasonerRegistry.getOWLReasoner();
      if (r.equals("RDFS-FULL")) { rs = org.apache.jena.reasoner.rulesys.RDFSRuleReasonerFactory.theInstance().create(null); rs.setParameter(ReasonerVocabulary.PROPsetRDFSLevel, "full"); }
      System.out.println("==== reasoner "+r);
      Model empty = ModelFactory.createInfModel(rs, ModelFactory.createDefaultModel());
      q("bnode-prop", empty, P+"SELECT * WHERE { [] rdf:type rdf:Property }");
      q("count-bnode-prop", empty, P+"SELECT (COUNT(*) AS ?c) WHERE { [] rdf:type rdf:Property }");
      q("count-bnode-res", empty, P+"SELECT (COUNT(*) AS ?c) WHERE { [] rdf:type rdfs:Resource }");
      Model d = ModelFactory.createDefaultModel();
      d.read(new StringReader(P.replace("PREFIX","@prefix").replaceAll("<([^>]*)> @prefix","<$1> .\n@prefix")+" .\nex:s ex:p \"0100\"^^xsd:integer, \"100\"^^xsd:decimal, \"1.0\"^^xsd:double, \"+1\"^^xsd:integer ."), null, "TTL");
      Model inf = ModelFactory.createInfModel(rs, d);
      q("lits", inf, P+"SELECT ?x WHERE { ex:s ex:p ?x }");
      q("lit-by-value-0100", inf, P+"SELECT ?x WHERE { ex:s ex:p 100 }");
      q("count-bnode-obj", inf, P+"SELECT (COUNT(*) AS ?c) WHERE { ex:s ex:p [] }");
    }
    // SE-4
    Model m = ModelFactory.createDefaultModel();
    m.read(new StringReader("@prefix ex: <http://example.org/> . ex:a ex:p 1 . ex:b ex:p 1 ."), null, "TTL");
    Dataset ds = DatasetFactory.wrap(DatasetGraphFactory.create()); ds.getDefaultModel().add(m);
    UpdateAction.parseExecute("PREFIX ex: <http://example.org/> INSERT { _:x ex:q ?v } WHERE { { SELECT ?v { ?s ex:p ?v } } }", ds);
    System.out.println("SE4 subselect: q-triples="+ds.getDefaultModel().listStatements(null, ds.getDefaultModel().createProperty("http://example.org/q"), (RDFNode)null).toList());
    Dataset ds2 = DatasetFactory.wrap(DatasetGraphFactory.create()); ds2.getDefaultModel().add(m);
    UpdateAction.parseExecute("PREFIX ex: <http://example.org/> INSERT { ex:k ex:r [] } WHERE { ?s ex:p ?v }", ds2);
    System.out.println("SE4 plain 2 solutions: "+ds2.getDefaultModel().listStatements(null, ds2.getDefaultModel().createProperty("http://example.org/r"), (RDFNode)null).toList());
    Dataset ds3 = DatasetFactory.wrap(DatasetGraphFactory.create()); ds3.getDefaultModel().add(m);
    UpdateAction.parseExecute("PREFIX ex: <http://example.org/> INSERT { ex:k ex:r [] } WHERE { { SELECT DISTINCT ?v WHERE { ?s ex:p ?v } } UNION { SELECT DISTINCT ?v WHERE { ?s ex:p ?v } } }", ds3);
    System.out.println("SE4 dup union: "+ds3.getDefaultModel().listStatements(null, ds3.getDefaultModel().createProperty("http://example.org/r"), (RDFNode)null).toList());
  }
}
