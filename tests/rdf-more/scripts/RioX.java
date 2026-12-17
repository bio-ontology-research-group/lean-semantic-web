import org.eclipse.rdf4j.rio.*; import org.eclipse.rdf4j.model.*; import java.io.*; import java.util.*;
public class RioX { public static void main(String[] a) throws Exception {
  for (int i = 0; i < a.length; i++) { String n = new File(a[i]).getName();
    try (InputStream in = new FileInputStream(a[i])) {
      RDFParser p = Rio.createParser(RDFFormat.RDFXML); Model m = new org.eclipse.rdf4j.model.impl.LinkedHashModel();
      p.setRDFHandler(new org.eclipse.rdf4j.rio.helpers.StatementCollector(m));
      p.setParseErrorListener(new ParseErrorListener(){ public void warning(String s,long l,long c){System.out.println("  WARN "+s);} public void error(String s,long l,long c){System.out.println("  ERR "+s);} public void fatalError(String s,long l,long c){System.out.println("  FATAL "+s);} });
      p.parse(in, "http://base.example/doc");
      List<String> l = new ArrayList<>(); for (Statement s : m) l.add(t(s.getSubject()) + " " + t(s.getPredicate()) + " " + t(s.getObject())); Collections.sort(l);
      System.out.println(n + " OK " + m.size()); for (String x : l) System.out.println("    " + x);
    } catch (Throwable e) { String msg=String.valueOf(e.getMessage()).replace("\n"," "); System.out.println(n + " ERROR " + e.getClass().getSimpleName() + " " + msg.substring(0, Math.min(200, msg.length()))); } } }
  static String t(Value v) { if (v instanceof BNode) return "_:b"; if (v instanceof IRI) return "<" + v.stringValue() + ">"; Literal l = (Literal) v; return "\"" + l.getLabel().replace("\n","\\n") + "\"" + (l.getLanguage().isPresent() ? "@" + l.getLanguage().get() : "^^<" + l.getDatatype() + ">"); } }
