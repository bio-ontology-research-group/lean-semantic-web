import org.apache.jena.query.*; import org.apache.jena.rdf.model.*; import org.apache.jena.riot.*;
public class JenaEnt { public static void main(String[] a) throws Exception {
  Model data = RDFDataMgr.loadModel(a[0]);
  Model schema = ModelFactory.createDefaultModel();
  InfModel inf = ModelFactory.createRDFSModel(schema, data);
  for (int i = 1; i < a.length; i++) {
    String q = new String(java.nio.file.Files.readAllBytes(java.nio.file.Paths.get(a[i])));
    for (String regime : new String[]{"simple", "rdfs"}) {
      Model m = regime.equals("simple") ? data : inf;
      StringBuilder sb = new StringBuilder();
      try (QueryExecution qe = QueryExecutionFactory.create(q, m)) {
        ResultSet rs = qe.execSelect(); while (rs.hasNext()) sb.append(rs.next().get("x")).append(" ");
      } catch (Throwable t) { sb.append("ERROR " + t); }
      System.out.println(new java.io.File(a[i]).getName() + " [" + regime + "]: { " + sb + "}");
    }
  }
}}
