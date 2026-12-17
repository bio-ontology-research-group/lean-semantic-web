import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.formats.*;
import java.io.*;
import java.util.*;
public class RT {
  static void dump(String tag, OWLOntology o){
    System.out.println("  ["+tag+"] axioms="+o.getAxiomCount()+" ontAnnots="+o.getAnnotations().size());
    for(OWLAnnotation a: new TreeSet<>(o.getAnnotations())) System.out.println("    ONTANN "+a);
    TreeSet<String> s=new TreeSet<>(); for(OWLAxiom a:o.getAxioms()) if(!(a instanceof OWLDeclarationAxiom)) s.add(a.toString());
    for(String x:s) System.out.println("    "+x);
  }
  public static void main(String[] a) throws Exception {
    File in=new File(a[0]); String out=a[1];
    OWLOntologyManager m=OWLManager.createOWLOntologyManager();
    OWLOntology o=m.loadOntologyFromOntologyDocument(in);
    System.out.println("== "+in.getName()+" loaded");
    dump("input",o);
    for(String fmt: new String[]{"rdfxml","turtle"}){
      OWLDocumentFormat f= fmt.equals("rdfxml")? new RDFXMLDocumentFormat(): new TurtleDocumentFormat();
      File of=new File(out, in.getName()+"."+fmt);
      m.saveOntology(o,f,IRI.create(of));
      OWLOntologyManager m2=OWLManager.createOWLOntologyManager();
      OWLOntology o2=m2.loadOntologyFromOntologyDocument(of);
      dump("reload-"+fmt,o2);
    }
  }
}
