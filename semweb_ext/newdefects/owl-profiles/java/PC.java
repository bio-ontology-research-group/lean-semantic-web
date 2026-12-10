import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.profiles.*;
import java.io.File;
public class PC {
  public static void main(String[] a) throws Exception {
    String which = a[0];
    for (int i = 1; i < a.length; i++) {
      OWLOntology o = OWLManager.createOWLOntologyManager().loadOntologyFromOntologyDocument(new File(a[i]));
      OWLProfile p = which.equals("QL") ? new OWL2QLProfile() : which.equals("EL") ? new OWL2ELProfile() : new OWL2RLProfile();
      OWLProfileReport r = p.checkOntology(o);
      System.out.println(new File(a[i]).getName()+" "+which+" inProfile="+r.isInProfile());
      for (OWLProfileViolation v : r.getViolations()) { String s=v.toString().replaceAll("\\s+"," "); System.out.println("    "+s.substring(0,Math.min(220,s.length()))); }
    }
  }
}
