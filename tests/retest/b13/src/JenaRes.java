import org.apache.jena.query.*; import org.apache.jena.riot.*; import org.apache.jena.riot.resultset.ResultSetLang;
import java.io.*;
public class JenaRes { public static void main(String[] a) throws Exception {
  for (String f : a) { System.out.print(new File(f).getName() + ": ");
    try (InputStream in = new FileInputStream(f)) {
      ResultSet rs = ResultSetMgr.read(in, ResultSetLang.RS_XML);
      StringBuilder sb = new StringBuilder("OK vars=" + rs.getResultVars() + " rows=");
      int n = 0; while (rs.hasNext()) { rs.next(); n++; } System.out.println(sb.append(n));
    } catch (Throwable t) { System.out.println("ERROR " + t.getClass().getSimpleName() + ": " + String.valueOf(t.getMessage()).split("\n")[0]); } } } }
