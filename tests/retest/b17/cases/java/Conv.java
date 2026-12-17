import org.openprovenance.prov.interop.InteropFramework;
import org.openprovenance.prov.model.*;
import org.openprovenance.prov.model.interop.Formats;
public class Conv {
  public static void main(String[] a) throws Exception {
    InteropFramework i = new InteropFramework();
    Document d = i.readDocumentFromFile(a[0]);
    if (d == null) { System.out.println("PARSE RESULT: null"); return; }
    i.writeDocument(System.out, d, Formats.ProvFormat.PROVN);
    System.out.println();
  }
}
