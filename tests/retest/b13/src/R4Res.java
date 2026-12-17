import org.eclipse.rdf4j.query.*; import org.eclipse.rdf4j.query.resultio.*; import org.eclipse.rdf4j.query.impl.*;
import java.io.*;
public class R4Res { public static void main(String[] a) throws Exception {
  for (String f : a) { String nm = new File(f).getName() + ": ";
    try (InputStream in = new FileInputStream(f)) {
      TupleQueryResultBuilder b = new TupleQueryResultBuilder();
      QueryResultIO.parseTuple(in, TupleQueryResultFormat.SPARQL, b, org.eclipse.rdf4j.model.impl.SimpleValueFactory.getInstance());
      TupleQueryResult r = b.getQueryResult(); int n = 0; java.util.List<String> v = r.getBindingNames(); while (r.hasNext()) { r.next(); n++; }
      System.out.println(nm + "OK vars=" + v + " rows=" + n);
    } catch (Throwable t) { System.out.println(nm + "ERROR " + t.getClass().getSimpleName() + ": " + String.valueOf(t.getMessage()).split("\n")[0]); } } } }
