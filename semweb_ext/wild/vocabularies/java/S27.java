import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.*;
import org.semanticweb.owlapi.io.*;
import org.semanticweb.owlapi.profiles.*;
import java.io.File;
import java.util.*;

public class S27 {
  static final String S="http://www.w3.org/2004/02/skos/core#", X="http://example.org/t#";
  static OWLOntologyManager m; static OWLDataFactory df;
  static OWLObjectProperty p(String n){return df.getOWLObjectProperty(IRI.create(S+n));}
  public static void main(String[] a) throws Exception {
    String variant=a[1]; // s27 | s46 | weak27 | ex27 | ex27only
    m = OWLManager.createOWLOntologyManager(); df=m.getOWLDataFactory();
    OWLOntology o = m.loadOntologyFromOntologyDocument(new FileDocumentSource(new File(a[0])));
    List<OWLAxiom> add = new ArrayList<>();
    OWLNamedIndividual A=ind("A"),B=ind("B"),C=ind("C");
    switch(variant){
      case "s27": add.add(df.getOWLDisjointObjectPropertiesAxiom(p("related"),p("broaderTransitive"))); break;
      case "s46": add.add(df.getOWLDisjointObjectPropertiesAxiom(p("exactMatch"),p("broadMatch"),p("relatedMatch"))); break;
      case "weak27": add.add(df.getOWLDisjointObjectPropertiesAxiom(p("related"),p("broader"))); break;
    }
    String data = a.length>2? a[2] : "ex27";
    switch(data){
      case "ex27": // Example 27: A broader B. B broader C. A related C
        add.add(df.getOWLObjectPropertyAssertionAxiom(p("broader"),A,B));
        add.add(df.getOWLObjectPropertyAssertionAxiom(p("broader"),B,C));
        add.add(df.getOWLObjectPropertyAssertionAxiom(p("related"),A,C)); break;
      case "ex26": // Example 26-like direct: A broader B ; related B
        add.add(df.getOWLObjectPropertyAssertionAxiom(p("broader"),A,B));
        add.add(df.getOWLObjectPropertyAssertionAxiom(p("related"),A,B)); break;
      case "ex29": // A narrower B ; related C ... (B narrower C) via inverse
        add.add(df.getOWLObjectPropertyAssertionAxiom(p("narrower"),C,B));
        add.add(df.getOWLObjectPropertyAssertionAxiom(p("narrower"),B,A));
        add.add(df.getOWLObjectPropertyAssertionAxiom(p("related"),A,C)); break;
      case "s46d": // direct: A exactMatch B ; A broadMatch B
        add.add(df.getOWLObjectPropertyAssertionAxiom(p("exactMatch"),A,B));
        add.add(df.getOWLObjectPropertyAssertionAxiom(p("broadMatch"),A,B)); break;
      case "s46t": // via transitivity of exactMatch: A exact B, B exact C, A broadMatch C
        add.add(df.getOWLObjectPropertyAssertionAxiom(p("exactMatch"),A,B));
        add.add(df.getOWLObjectPropertyAssertionAxiom(p("exactMatch"),B,C));
        add.add(df.getOWLObjectPropertyAssertionAxiom(p("broadMatch"),A,C)); break;
    }
    for (OWLAxiom ax: add) m.addAxiom(o,ax);
    OWLProfileReport r = new OWL2DLProfile().checkOntology(o);
    Map<String,Integer> cnt=new TreeMap<>(); for (OWLProfileViolation v: r.getViolations()) cnt.merge(v.getClass().getSimpleName(),1,Integer::sum);
    System.out.println("["+variant+"] OWL2DL in profile="+r.isInProfile()+" "+cnt);
    for (String rf : new String[]{"org.semanticweb.HermiT.ReasonerFactory","openllet.owlapi.OpenlletReasonerFactory"}) {
      String name=rf.substring(rf.lastIndexOf('.')+1);
      try {
        OWLReasonerFactory fac = rf.contains("Openllet")? (OWLReasonerFactory) Class.forName(rf).getMethod("getInstance").invoke(null) : (OWLReasonerFactory) Class.forName(rf).getDeclaredConstructor().newInstance();
        OWLReasoner re = fac.createReasoner(o);
        System.out.println("  "+name+": consistent="+re.isConsistent()); re.dispose();
      } catch (Throwable e){ Throwable c=e; while(c.getCause()!=null)c=c.getCause(); System.out.println("  "+name+": EXC "+c.getClass().getSimpleName()+": "+String.valueOf(c.getMessage()).split("\n")[0]); }
    }
  }
  static OWLNamedIndividual ind(String n){return df.getOWLNamedIndividual(IRI.create(X+n));}
}
