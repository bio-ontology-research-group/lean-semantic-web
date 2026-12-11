import org.eclipse.rdf4j.rio.*; import org.eclipse.rdf4j.model.*; import java.io.*; import java.util.*;
public class Rio4 { public static void main(String[] a) throws Exception {
  RDFFormat fmt = a[0].equals("nt") ? RDFFormat.NTRIPLES : RDFFormat.TURTLE;
  for (int i = 1; i < a.length; i++) { String n = new File(a[i]).getName();
    try (InputStream in = new FileInputStream(a[i])) {
      Model m = org.eclipse.rdf4j.rio.Rio.parse(in, "http://base.example/", fmt);
      List<String> l = new ArrayList<>(); for (Statement s : m) l.add(t(s.getSubject()) + " " + t(s.getPredicate()) + " " + t(s.getObject())); Collections.sort(l);
      System.out.println(n + " OK " + m.size()); for (String x : l) System.out.println("    " + x);
    } catch (Throwable e) { System.out.println(n + " ERROR " + e.getClass().getSimpleName() + " " + String.valueOf(e.getMessage()).replace("\n", " ").substring(0, Math.min(150, String.valueOf(e.getMessage()).length()))); } } }
  static String t(Value v) { if (v instanceof BNode) return "_:b"; if (v instanceof IRI) return "<" + v.stringValue() + ">"; Literal l = (Literal) v; return "\"" + l.getLabel() + "\"" + (l.getLanguage().isPresent() ? "@" + l.getLanguage().get() : "^^<" + l.getDatatype() + ">"); } }
