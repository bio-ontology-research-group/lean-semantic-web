import org.apache.jena.rdf.model.*; import org.apache.jena.query.*; import org.apache.jena.reasoner.*; import org.apache.jena.vocabulary.*; import java.util.*;
public class EntJena {
  static void q(Model m, String name, String q) {
    try (QueryExecution qe = QueryExecutionFactory.create(q, m)) {
      ResultSet rs = qe.execSelect(); List<String> rows = new ArrayList<>();
      while (rs.hasNext()) { QuerySolution s = rs.next(); StringBuilder b = new StringBuilder();
        for (String v : rs.getResultVars()) b.append(v+"="+s.get(v)+" "); rows.add(b.toString().trim()); }
      Collections.sort(rows); System.out.println("["+name+"] rows="+rows.size()); for (String r : rows) System.out.println("   "+r);
    }
  }
  public static void main(String[] a) { org.apache.jena.sys.JenaSystem.init();
    String P = "PREFIX rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> PREFIX rdfs: <http://www.w3.org/2000/01/rdf-schema#> PREFIX xsd: <http://www.w3.org/2001/XMLSchema#> ";
    for (String kind : new String[]{"RDFS-full","RDFS-default"}) {
      Reasoner r = kind.equals("RDFS-full") ? ReasonerRegistry.getRDFSReasoner() : ReasonerRegistry.getRDFSSimpleReasoner();
      InfModel m = ModelFactory.createInfModel(r, ModelFactory.createDefaultModel());
      System.out.println("==== Jena reasoner " + kind + ", empty graph");
      q(m, "O4 ?x a rdf:Property", P+"SELECT ?x WHERE { ?x rdf:type rdf:Property }");
      q(m, "O5 rdf:type rdf:type ?o (ask-like)", P+"SELECT ?o WHERE { rdf:type rdf:type ?o }");
      q(m, "O5 ?x rdfs:domain ?y", P+"SELECT ?x ?y WHERE { ?x rdfs:domain ?y }");
    }
  }
}
