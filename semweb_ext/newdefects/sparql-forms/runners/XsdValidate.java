import javax.xml.validation.*; import javax.xml.XMLConstants; import javax.xml.transform.stream.StreamSource; import java.io.File;
public class XsdValidate { public static void main(String[] a) throws Exception {
  Schema s = SchemaFactory.newInstance(XMLConstants.W3C_XML_SCHEMA_NS_URI).newSchema(new File(a[0]));
  for (int i=1;i<a.length;i++){ String n=new File(a[i]).getName(); try { s.newValidator().validate(new StreamSource(new File(a[i]))); System.out.println(n+": VALID"); } catch(Exception e){ System.out.println(n+": INVALID "+e.getMessage()); } } } }
