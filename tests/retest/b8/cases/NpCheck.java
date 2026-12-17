import org.nanopub.*;
import java.io.File;
public class NpCheck {
  public static void main(String[] a) throws Exception {
    for (String f : a) {
      try { Nanopub n = new NanopubImpl(new File(f)); System.out.println(f.replaceAll(".*/","")+" -> ACCEPTED, uri="+n.getUri()+", assertion triples="+n.getAssertion().size()); }
      catch (Exception e) { System.out.println(f.replaceAll(".*/","")+" -> REJECTED "+e.getClass().getSimpleName()+": "+e.getMessage()); }
    }
  }
}
