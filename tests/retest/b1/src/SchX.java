import javax.xml.XMLConstants; import javax.xml.transform.stream.StreamSource; import javax.xml.validation.*; import java.io.*; import java.nio.file.*; import java.util.*;
public class SchX { public static void main(String[] a) throws Exception {
 String prefix=a[0]; System.out.println("# "+a[1]);
 File[] fs=new File("cases/xsd").listFiles((d,n)->n.startsWith(prefix)&&n.endsWith(".xsd")); Arrays.sort(fs);
 for (File f: fs) { String n=f.getName().replace(".xsd","");
  SchemaFactory sf=(SchemaFactory)Class.forName(a[2]).getDeclaredConstructor().newInstance();
  Schema s; try { s=sf.newSchema(new StreamSource(f)); } catch(Exception e){ System.out.println(n+" SCHEMA REJECTED: "+e.getMessage().replace("\n"," ")); continue; }
  StringBuilder sb=new StringBuilder();
  for (String l: Files.readAllLines(Paths.get("cases/xsd/"+n+".inst"))) { if(l.trim().isEmpty()) continue;
   String r; try { s.newValidator().validate(new StreamSource(new StringReader(l))); r="valid"; } catch(Exception e){ r="invalid ("+e.getMessage()+")"; }
   sb.append(l+" -> "+r+" ; "); }
  System.out.println(n+" SCHEMA OK; "+sb); }}}
