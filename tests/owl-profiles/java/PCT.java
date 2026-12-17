import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.profiles.*;
import java.io.File;
public class PCT { public static void main(String[] a) throws Exception {
  OWLOntology o = OWLManager.createOWLOntologyManager().loadOntologyFromOntologyDocument(new File(a[0]));
  int k=0; for (OWLProfileViolation v : new OWL2QLProfile().checkOntology(o).getViolations()) { String s=v.toString().replaceAll("\\s+"," "); if (s.contains("Irreflexive")) System.out.println(s.substring(0,Math.min(260,s.length()))); }
}}
