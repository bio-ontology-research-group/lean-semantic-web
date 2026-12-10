import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.profiles.*;
import java.io.File;
public class ProfileCheck {
  public static void main(String[] a) throws Exception {
    for (String f : a) {
      OWLOntology o = OWLManager.createOWLOntologyManager().loadOntologyFromOntologyDocument(new File(f));
      for (OWLProfile p : new OWLProfile[]{new OWL2ELProfile(), new OWL2RLProfile()}) {
        OWLProfileReport r = p.checkOntology(o);
        System.out.println(new File(f).getName()+" "+p.getName()+" inProfile="+r.isInProfile());
        for (OWLProfileViolation v : r.getViolations()) System.out.println("    "+v.toString().replaceAll("\\s+"," ").substring(0,Math.min(200,v.toString().length())));
      }
    }
  }
}
