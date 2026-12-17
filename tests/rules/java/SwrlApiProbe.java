import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import org.swrlapi.factory.SWRLAPIFactory;
import org.swrlapi.core.SWRLRuleEngine;
import java.io.File;
import java.util.*;

/** Load an ontology with SWRL rules, run SWRLAPI's Drools engine, print the ABox after inference. */
public class SwrlApiProbe {
  public static void main(String[] a) throws Exception {
    OWLOntologyManager m = OWLManager.createOWLOntologyManager();
    OWLOntology o = m.loadOntologyFromOntologyDocument(new File(a[0]));
    Set<OWLAxiom> before = new HashSet<>(o.getAxioms());
    try {
      SWRLRuleEngine eng = SWRLAPIFactory.createSWRLRuleEngine(o);
      eng.infer();
    } catch (Throwable e) {
      Throwable c = e; while (c.getCause() != null) c = c.getCause();
      System.out.println("SWRLAPI ERROR: " + e.getClass().getSimpleName() + " / " + c.getClass().getSimpleName() + ": " + String.valueOf(c.getMessage()).split("\n")[0]);
    }
    List<String> added = new ArrayList<>();
    for (OWLAxiom ax : o.getAxioms()) if (!before.contains(ax)) added.add(ax.toString());
    Collections.sort(added);
    System.out.println("new axioms after infer: " + added.size());
    for (String s : added) System.out.println("  + " + s);
  }
}
