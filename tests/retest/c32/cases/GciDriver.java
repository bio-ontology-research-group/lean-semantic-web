// Driver only: loads an ontology and calls owltools' own MacroExpansionGCIVisitor (the GCI table of OBO syntax 7.3).
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import java.io.File;
public class GciDriver {
  public static void main(String[] a) throws Exception {
    OWLOntologyManager m = OWLManager.createOWLOntologyManager();
    OWLOntology o = m.loadOntologyFromOntologyDocument(new File(a[0]));
    org.obolibrary.macro.MacroExpansionGCIVisitor v = new org.obolibrary.macro.MacroExpansionGCIVisitor(o, OWLManager.createOWLOntologyManager(), false);
    OWLOntology g = v.createGCIOntology();
    System.out.println("GCI axioms produced: " + g.getAxiomCount());
    for (OWLAxiom ax : g.getAxioms()) System.out.println(ax);
  }
}
