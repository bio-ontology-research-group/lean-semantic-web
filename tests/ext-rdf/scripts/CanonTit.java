import com.apicatalog.rdf.canon.RdfCanon; import com.apicatalog.rdf.nquads.NQuadsReader;
import java.io.*; import java.nio.charset.StandardCharsets; import java.nio.file.*;
public class CanonTit { public static void main(String[] a) throws Exception {
  for (int i = 1; i < a.length; i++) { String n = new File(a[i]).getName().replaceAll("\\.nq$", ""); String r;
    try { RdfCanon canon = RdfCanon.create("SHA-256");
      try (NQuadsReader rd = new NQuadsReader(new InputStreamReader(new FileInputStream(a[i]), StandardCharsets.UTF_8))) { rd.provide(canon); }
      StringBuilder sb = new StringBuilder(); canon.provide((java.util.function.Consumer<String>) sb::append); r = sb.toString();
    } catch (Throwable e) { r = "ERR " + e.getClass().getSimpleName() + " " + String.valueOf(e.getMessage()) + "\n"; }
    Files.write(Paths.get(a[0], n + ".titanium-rdfc"), r.getBytes(StandardCharsets.UTF_8)); } } }
