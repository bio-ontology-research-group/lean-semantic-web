import org.apache.jena.query.*; import org.apache.jena.rdf.model.*; import org.apache.jena.geosparql.configuration.GeoSPARQLConfig; import java.util.*;
public class JenaGeo { public static void main(String[] a) throws Exception {
  GeoSPARQLConfig.setupMemoryIndex();
  Model m = ModelFactory.createDefaultModel();
  for (var e : Q.read(a[0]).entrySet()) {
    try (QueryExecution qe = QueryExecutionFactory.create(QueryFactory.create(e.getValue()), m)) {
      ResultSet rs = qe.execSelect();
      while (rs.hasNext()) { QuerySolution s = rs.next(); StringBuilder sb=new StringBuilder();
        for (Iterator<String> it = s.varNames(); it.hasNext();) { String v=it.next(); sb.append(v+"="+s.get(v)+" "); }
        System.out.println(e.getKey()+" :: "+(sb.length()==0?"(unbound / error)":sb)); }
    } catch (Throwable t) { System.out.println(e.getKey()+" :: EXCEPTION "+t.getClass().getSimpleName()+": "+String.valueOf(t.getMessage()).split("\n")[0]); }
  } } }
