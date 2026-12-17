import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.*;
import java.io.File;
public class EqCheck {
  public static void main(String[] a) throws Exception {
    OWLOntologyManager m = OWLManager.createOWLOntologyManager();
    OWLOntology o = m.loadOntologyFromOntologyDocument(new File(a[1]));
    OWLReasonerFactory f = (OWLReasonerFactory)Class.forName(a[0]).getDeclaredConstructor().newInstance();
    OWLReasoner r = f.createReasoner(o);
    OWLDataFactory df = m.getOWLDataFactory();
    OWLClass P = df.getOWLClass(IRI.create("http://example.org/prof3#P")), Q = df.getOWLClass(IRI.create("http://example.org/prof3#Q"));
    System.out.println(a[0]+" P subClassOf Q entailed: " + r.getSuperClasses(P,false).containsEntity(Q) + " / equivalents of P: " + r.getEquivalentClasses(P));
  }
}
