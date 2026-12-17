import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.profiles.*;
import org.semanticweb.owlapi.reasoner.*;
import org.semanticweb.owlapi.io.*;
import java.io.*;
import java.util.*;

public class Probe {
  static void prof(String tag, OWLOntology o) {
    OWLProfileReport r = new OWL2DLProfile().checkOntology(o);
    System.out.println(tag + " DL profile: " + (r.isInProfile() ? "IN" : "NOT IN"));
    for (OWLProfileViolation v : r.getViolations()) System.out.println("   violation: " + v.getClass().getSimpleName() + " : " + v);
  }
  static void reason(String tag, OWLOntology o, OWLReasonerFactory f, String name) {
    try {
      OWLReasoner rs = f.createReasoner(o);
      System.out.println(tag + " " + name + " consistent=" + rs.isConsistent());
      rs.dispose();
    } catch (Throwable e) { System.out.println(tag + " " + name + " EXC " + e.getClass().getSimpleName() + ": " + String.valueOf(e.getMessage()).split("\n")[0]); }
  }
  public static void main(String[] a) throws Exception {
    File in = new File(a[0]);
    OWLOntologyManager m = OWLManager.createOWLOntologyManager();
    OWLOntology o = m.loadOntologyFromOntologyDocument(in);
    prof("functional", o);
    File rdf = new File(a[1]);
    OWLDocumentFormat fmt;
    try { fmt = (OWLDocumentFormat) Class.forName("org.semanticweb.owlapi.formats.RDFXMLDocumentFormat").getDeclaredConstructor().newInstance(); }
    catch (ClassNotFoundException e) { fmt = (OWLDocumentFormat) Class.forName("org.semanticweb.owlapi.io.RDFXMLOntologyFormat").getDeclaredConstructor().newInstance(); }
    m.saveOntology(o, fmt, IRI.create(rdf));
    OWLOntologyManager m2 = OWLManager.createOWLOntologyManager();
    OWLOntology o2 = m2.loadOntologyFromOntologyDocument(rdf);
    prof("rdfxml-roundtrip", o2);
    System.out.println("axioms fn=" + o.getAxiomCount() + " rdf=" + o2.getAxiomCount());
    for (OWLAxiom x : o2.getAxioms()) if (x.isOfType(AxiomType.EQUIVALENT_OBJECT_PROPERTIES)) System.out.println("  rdf equiv axiom: " + x);
    for (int i = 2; i + 1 < a.length; i += 2) {
      try {
        OWLReasonerFactory f = (OWLReasonerFactory) Class.forName(a[i]).getDeclaredConstructor().newInstance();
        reason("functional", o, f, a[i+1]); reason("rdfxml-roundtrip", o2, f, a[i+1]);
      } catch (Throwable e) { System.out.println("factory " + a[i] + " failed " + e); }
    }
  }
}
