import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import java.io.*; import java.util.*; import org.semanticweb.owlapi.io.*;
public class St {
  public static void main(String[] a) throws Exception {
    for(String strict: new String[]{"false","true"}) {
      OWLOntologyManager m=OWLManager.createOWLOntologyManager();
      OWLOntologyLoaderConfiguration cfg=new OWLOntologyLoaderConfiguration().setStrict(strict.equals("true"));
      OWLOntology o=m.loadOntologyFromOntologyDocument(new FileDocumentSource(new File(a[0])), cfg);
      System.out.println("  strict="+strict+" axioms="+o.getAxiomCount()+" ontAnn="+o.getAnnotations().size());
      TreeSet<String> s=new TreeSet<>(); for(OWLAxiom x:o.getAxioms()) if(!(x instanceof OWLDeclarationAxiom)) s.add(x.toString().replace("^^xsd:string","")); for(String x:s) System.out.println("    "+x);
      for(OWLAnnotation x:o.getAnnotations()) System.out.println("    ONTANN "+x.toString().replace("^^xsd:string",""));
    }
  }
}
