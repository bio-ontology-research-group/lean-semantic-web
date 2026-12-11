import java.io.*;
import java.util.*;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;

/** Load an ontology document with the OWL API and print its axioms, sorted.
 *  usage: Load <file> [outFormatClass outFile]   */
public class Load {
  public static void main(String[] a) throws Exception {
    OWLOntologyManager m = OWLManager.createOWLOntologyManager();
    OWLOntology o;
    try {
      String inf = System.getenv("INFMT");
      Class<?> fc = null;
      if (inf != null) for (String c : inf.split(",")) { try { fc = Class.forName(c); break; } catch (ClassNotFoundException e) {} }
      String pcn = System.getenv("INPARSER"); boolean pcok = false;
      if (pcn != null) { try { Class.forName(pcn); pcok = true; } catch (ClassNotFoundException e) {} }
      if (fc != null || pcok) {
        Object fmt = fc == null ? null : fc.newInstance();
        java.lang.reflect.Constructor<?> k = null;
        if (fmt != null) for (java.lang.reflect.Constructor<?> cc : Class.forName("org.semanticweb.owlapi.io.FileDocumentSource").getConstructors())
          if (cc.getParameterTypes().length == 2 && cc.getParameterTypes()[0] == File.class && cc.getParameterTypes()[1].isInstance(fmt)) k = cc;
        if (k == null) {
          String pc = System.getenv("INPARSER");
          System.out.println("NOTE no format hint in this version; calling parser " + pc + " directly");
          o = m.createOntology();
          Object parser = Class.forName(pc).newInstance();
          java.lang.reflect.Method pm = null;
          for (java.lang.reflect.Method mm : parser.getClass().getMethods())
            if (mm.getName().equals("parse") && mm.getParameterTypes().length == 2
                && mm.getParameterTypes()[1] == OWLOntology.class && mm.getParameterTypes()[0].isAssignableFrom(org.semanticweb.owlapi.io.FileDocumentSource.class)) pm = mm;
          pm.invoke(parser, new org.semanticweb.owlapi.io.FileDocumentSource(new File(a[0])), o);
        }
        else o = m.loadOntologyFromOntologyDocument((org.semanticweb.owlapi.io.OWLOntologyDocumentSource) k.newInstance(new File(a[0]), fmt));
      } else
        o = m.loadOntologyFromOntologyDocument(new File(a[0]));
    } catch (Throwable t) {
      if (t instanceof java.lang.reflect.InvocationTargetException) t = t.getCause();
      String s = String.valueOf(t.getMessage());
      System.out.println("LOAD-ERROR " + t.getClass().getSimpleName() + ": " + (s.length() > 700 ? s.substring(0, 700) + "..." : s));
      return;
    }
    System.out.println("FORMAT " + m.getOntologyFormat(o).getClass().getSimpleName());
    List<String> ax = new ArrayList<String>();
    for (OWLAxiom x : o.getAxioms()) ax.add(x.toString());
    Collections.sort(ax);
    for (String s : ax) System.out.println("  " + s);
    for (OWLAnnotation an : o.getAnnotations()) System.out.println("  ONTOLOGY-ANNOTATION " + an);
    if (a.length > 2) {
      Object fmt = Class.forName(a[1]).newInstance();
      java.lang.reflect.Method sv = null;
      for (java.lang.reflect.Method mm : m.getClass().getMethods())
        if (mm.getName().equals("saveOntology") && mm.getParameterTypes().length == 3
            && mm.getParameterTypes()[2] == IRI.class) sv = mm;
      sv.invoke(m, o, fmt, IRI.create(new File(a[2])));
      System.out.println("SAVED " + a[2]);
    }
  }
}
