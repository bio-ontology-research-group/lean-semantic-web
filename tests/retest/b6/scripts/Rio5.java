import org.eclipse.rdf4j.rio.*; import org.eclipse.rdf4j.model.*; import java.io.*; import java.util.*;
public class Rio5 { public static void main(String[] a) throws Exception {
  RDFFormat fmt = switch(a[0]){case "nt"->RDFFormat.NTRIPLES; case "nq"->RDFFormat.NQUADS; case "trig"->RDFFormat.TRIG; default->RDFFormat.TURTLE;};
  for (int i = 1; i < a.length; i++) { String n = new File(a[i]).getName();
    try (InputStream in = new FileInputStream(a[i])) {
      Model m = Rio.parse(in, "http://base.example/", fmt);
      List<String> l = new ArrayList<>(); for (Statement s : m) l.add(t(s.getSubject()) + " " + t(s.getPredicate()) + " " + t(s.getObject())+" | graph "+(s.getContext()==null?"(default)":s.getContext().stringValue())); Collections.sort(l);
      System.out.println(n + " OK " + m.size()); for (String x : l) System.out.println("    " + x);
    } catch (Throwable e) { String m=String.valueOf(e.getMessage()).replace("\n"," "); System.out.println(n + " ERROR " + e.getClass().getSimpleName() + " " + m.substring(0, Math.min(200, m.length()))); } } }
  static String t(Value v) { if (v instanceof BNode) return "_:"+((BNode) v).getID(); if (v instanceof IRI) return "<" + v.stringValue() + ">"; Literal l = (Literal) v; return "\"" + l.getLabel() + "\"" + (l.getLanguage().isPresent() ? "@" + l.getLanguage().get() : "^^<" + l.getDatatype() + ">"); } }
