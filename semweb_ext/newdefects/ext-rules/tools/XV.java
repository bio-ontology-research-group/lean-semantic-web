import javax.xml.XMLConstants;
import javax.xml.transform.stream.StreamSource;
import javax.xml.validation.*;
import org.xml.sax.*;
import java.io.File;
public class XV {
  public static void main(String[] a) throws Exception {
    // a[0] = "xerces" or "jdk"; a[1] = schema; rest = instances
    SchemaFactory sf = a[0].equals("xerces")
      ? new org.apache.xerces.jaxp.validation.XMLSchemaFactory()
      : SchemaFactory.newDefaultInstance();
    final StringBuilder sb = new StringBuilder();
    ErrorHandler eh = new ErrorHandler() {
      public void warning(SAXParseException e){ sb.append("  warning: "+e.getMessage()+"\n"); }
      public void error(SAXParseException e){ sb.append("  error line "+e.getLineNumber()+": "+e.getMessage()+"\n"); }
      public void fatalError(SAXParseException e) throws SAXException { sb.append("  fatal line "+e.getLineNumber()+": "+e.getMessage()+"\n"); throw e; }
    };
    sf.setErrorHandler(eh);
    Schema s;
    try { s = sf.newSchema(new File(a[1])); } catch (SAXException e) { System.out.println("SCHEMA "+a[1]+" FAILED TO LOAD\n"+sb); return; }
    System.out.print("SCHEMA "+a[1]+" loaded\n"+sb); sb.setLength(0);
    for (int i=2;i<a.length;i++){
      Validator v = s.newValidator(); v.setErrorHandler(eh); sb.setLength(0);
      boolean ok=true;
      try { v.validate(new StreamSource(new File(a[i]))); } catch (SAXException e) { ok=false; }
      if (sb.toString().contains("error")) ok=false;
      System.out.print((ok?"VALID   ":"INVALID ")+a[i]+"\n"+sb);
    }
  }
}
