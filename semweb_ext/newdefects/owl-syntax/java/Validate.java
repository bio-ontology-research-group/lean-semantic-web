import java.io.File;
import javax.xml.XMLConstants;
import javax.xml.transform.stream.StreamSource;
import javax.xml.validation.*;
/** usage: Validate schema.xsd doc... ; JDK built-in XML Schema 1.0 validator (Xerces-J derived). */
public class Validate {
  public static void main(String[] a) throws Exception {
    SchemaFactory f = SchemaFactory.newInstance(XMLConstants.W3C_XML_SCHEMA_NS_URI);
    System.out.println("validator " + f.getClass().getName() + " java " + System.getProperty("java.version"));
    Schema s = f.newSchema(new File(a[0]));
    for (int i = 1; i < a.length; i++) {
      Validator v = s.newValidator();
      try { v.validate(new StreamSource(new File(a[i]))); System.out.println(new File(a[i]).getName() + ": VALID"); }
      catch (Exception e) { System.out.println(new File(a[i]).getName() + ": INVALID " + e.getMessage()); }
    }
  }
}
