// usage: java OwlProbe parse file      -> prints OWL API version, ontology id/annotations, all non-declaration axioms, unparsed triples count
//        java OwlProbe write file.ofn  -> loads, prints Turtle serialisation
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.formats.*;
import org.semanticweb.owlapi.io.*;
import java.io.*;
import java.util.*;
public class OwlProbe {
  public static void main(String[] a) throws Exception {
    String v = OWLManager.class.getPackage().getImplementationVersion();
    OWLOntologyManager m = OWLManager.createOWLOntologyManager();
    OWLOntology o = m.loadOntologyFromOntologyDocument(new File(a[1]));
    System.out.println("OWL API " + v + "  file=" + new File(a[1]).getName());
    if (a[0].equals("write")) {
      ByteArrayOutputStream out = new ByteArrayOutputStream();
      m.saveOntology(o, new TurtleDocumentFormat(), out);
      System.out.println(out.toString());
      return;
    }
    System.out.println("  id=" + o.getOntologyID());
    TreeSet<String> s = new TreeSet<>();
    for (OWLAnnotation x : o.getAnnotations()) s.add("ONTOLOGY-ANNOTATION " + x);
    for (OWLAxiom x : o.getAxioms()) if (!(x instanceof OWLDeclarationAxiom)) s.add(x.toString());
    for (String x : s) System.out.println("  " + x);
  }
}
