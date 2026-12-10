import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import java.io.*;
public class Cl {
  public static void main(String[] a) throws Exception {
    OWLOntologyManager m=OWLManager.createOWLOntologyManager();
    OWLOntology o=m.loadOntologyFromOntologyDocument(new File(a[0]));
    int ann=0, withAnn=0;
    for(OWLAnnotationAssertionAxiom x: o.getAxioms(AxiomType.ANNOTATION_ASSERTION)){ ann++; if(!x.getAnnotations().isEmpty()) withAnn++; }
    System.out.println("annotation assertions="+ann+" with axiom annotations="+withAnn);
    for(OWLAnnotationAssertionAxiom x: o.getAxioms(AxiomType.ANNOTATION_ASSERTION))
      if(x.getSubject().toString().contains("CL_4023064") && x.getValue().toString().contains("CGE interneuron")) System.out.println("  "+x);
    if(a.length>1){ m.saveOntology(o, IRI.create(new File(a[1]))); System.out.println("saved rdfxml "+a[1]); }
  }
}
