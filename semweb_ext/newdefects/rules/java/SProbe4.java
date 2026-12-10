import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.*;
import java.io.File;
import java.util.*;

public class SProbe {
  public static void main(String[] a) throws Exception {
    OWLOntologyManager m = OWLManager.createOWLOntologyManager();
    m.setOntologyLoaderConfiguration(m.getOntologyLoaderConfiguration().setMissingImportHandlingStrategy(MissingImportHandlingStrategy.SILENT));
    OWLOntology o;
    try { o = m.loadOntologyFromOntologyDocument(new File(a[0])); }
    catch (Exception e) { System.out.println("LOAD-ERROR: " + e.getClass().getSimpleName() + ": " + String.valueOf(e.getMessage()).split("\n")[0]); return; }
    System.out.println("axioms=" + o.getAxiomCount() + " logical=" + o.getLogicalAxiomCount());
    for (SWRLRule r : o.getAxioms(AxiomType.SWRL_RULE)) System.out.println("RULE: " + r);
    for (OWLAxiom ax : o.getAxioms()) if (!(ax instanceof SWRLRule) && ax.isLogicalAxiom()) System.out.println("AX: " + ax);
    if (a.length < 2) return;
    OWLReasonerFactory f;
    String which = a[1];
    if (which.equals("hermit")) f = new org.semanticweb.HermiT.ReasonerFactory();
    else f = new openllet.owlapi.OpenlletReasonerFactory();
    OWLReasoner r;
    try {
      r = f.createReasoner(o);
      System.out.println(which + " consistent=" + r.isConsistent());
      if (!r.isConsistent()) return;
      OWLDataFactory df = m.getOWLDataFactory();
      for (OWLNamedIndividual i : o.getIndividualsInSignature()) {
        StringBuilder sb = new StringBuilder("IND " + i.getIRI().getShortForm() + " types:");
        for (OWLClass c : r.getTypes(i, false).getFlattened()) if (!c.isOWLThing()) sb.append(' ').append(c.getIRI().getShortForm());
        for (OWLObjectProperty p : o.getObjectPropertiesInSignature()) {
          for (OWLNamedIndividual v : r.getObjectPropertyValues(i, p).getFlattened()) sb.append(" | ").append(p.getIRI().getShortForm()).append("->").append(v.getIRI().getShortForm());
        }
        for (OWLDataProperty p : o.getDataPropertiesInSignature()) {
          for (OWLLiteral v : r.getDataPropertyValues(i, p)) sb.append(" | ").append(p.getIRI().getShortForm()).append("->").append(v.getLiteral()).append("^^").append(v.getDatatype().getIRI().getShortForm());
        }
        System.out.println(sb);
      }
    } catch (Throwable e) { System.out.println(which + " ERROR: " + e.getClass().getName() + ": " + String.valueOf(e.getMessage()).split("\n")[0]); }
  }
}
