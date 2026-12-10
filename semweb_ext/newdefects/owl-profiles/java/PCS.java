import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.profiles.*;
import java.io.File;
import java.util.*;
public class PCS {
  public static void main(String[] a) throws Exception {
    for (String f : a) {
      try {
        OWLOntologyManager m = OWLManager.createOWLOntologyManager();
        OWLOntology o = m.loadOntologyFromOntologyDocument(new File(f));
        OWLProfileReport r = new OWL2QLProfile().checkOntology(o);
        int irr = 0; Set<String> kinds = new TreeSet<>();
        for (OWLProfileViolation v : r.getViolations()) {
          String s = v.toString();
          if (s.contains("Irreflexive") || s.contains("Irrefexive")) irr++; else kinds.add(s.replaceAll("\\s+"," ").substring(0, Math.min(40, s.length())));
        }
        int n = r.getViolations().size();
        System.out.println(new File(f).getName()+"\tinQL="+r.isInProfile()+"\tviolations="+n+"\tirreflexive="+irr+"\tother="+(n-irr));
      } catch (Throwable t) { System.out.println(new File(f).getName()+"\tERROR "+t.getClass().getSimpleName()); }
    }
  }
}
