import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.*;
import org.semanticweb.owlapi.io.*;
import java.io.File;
import java.util.*;

/** Load PROV-O, add individuals using the punned properties, ask what each reasoner infers. */
public class Punn {
  static final String P="http://www.w3.org/ns/prov#", X="http://example.org/t#";
  public static void main(String[] a) throws Exception {
    OWLOntologyManager m = OWLManager.createOWLOntologyManager();
    OWLDataFactory df = m.getOWLDataFactory();
    OWLOntology o = m.loadOntologyFromOntologyDocument(new FileDocumentSource(new File(a[0])));
    OWLNamedIndividual x=df.getOWLNamedIndividual(IRI.create(X+"x")), y=df.getOWLNamedIndividual(IRI.create(X+"y")),
       z=df.getOWLNamedIndividual(IRI.create(X+"z")), q=df.getOWLNamedIndividual(IRI.create(X+"q"));
    OWLObjectProperty spec=df.getOWLObjectProperty(IRI.create(P+"specializationOf")), rev=df.getOWLObjectProperty(IRI.create(P+"wasRevisionOf")),
       alt=df.getOWLObjectProperty(IRI.create(P+"alternateOf")), der=df.getOWLObjectProperty(IRI.create(P+"wasDerivedFrom")),
       infl=df.getOWLObjectProperty(IRI.create(P+"wasInfluencedBy"));
    OWLClass ent=df.getOWLClass(IRI.create(P+"Entity")), act=df.getOWLClass(IRI.create(P+"Activity"));
    m.addAxiom(o, df.getOWLObjectPropertyAssertionAxiom(spec,x,y));
    m.addAxiom(o, df.getOWLObjectPropertyAssertionAxiom(rev,z,q));
    // clash: y an Activity but specializationOf has range Entity and Entity disjoint with Activity
    m.addAxiom(o, df.getOWLClassAssertionAxiom(act,y));
    String[] facs = {"org.semanticweb.HermiT.ReasonerFactory","openllet.owlapi.OpenlletReasonerFactory"};
    for (String rf : facs) {
      String name = rf.substring(rf.lastIndexOf('.')+1);
      try {
        OWLReasonerFactory fac = rf.contains("Openllet")? (OWLReasonerFactory) Class.forName(rf).getMethod("getInstance").invoke(null) : (OWLReasonerFactory) Class.forName(rf).getDeclaredConstructor().newInstance();
        OWLReasoner re = fac.createReasoner(o);
        boolean cons = re.isConsistent();
        System.out.println(name+": consistent (y:Activity added; expect inconsistent since spec range Entity, Entity disj Activity) = "+cons);
        re.dispose();
      } catch (Throwable e) { Throwable c=e; while(c.getCause()!=null) c=c.getCause(); System.out.println(name+": EXC "+c); }
    }
    m.removeAxiom(o, df.getOWLClassAssertionAxiom(act,y));
    for (String rf : facs) {
      String name = rf.substring(rf.lastIndexOf('.')+1);
      OWLReasonerFactory fac = rf.contains("Openllet")? (OWLReasonerFactory) Class.forName(rf).getMethod("getInstance").invoke(null) : (OWLReasonerFactory) Class.forName(rf).getDeclaredConstructor().newInstance();
      OWLReasoner re = fac.createReasoner(o);
      System.out.println(name+": consistent="+re.isConsistent());
      System.out.println("  x types Entity? "+re.isEntailed(df.getOWLClassAssertionAxiom(ent,x))+"  y types Entity? "+re.isEntailed(df.getOWLClassAssertionAxiom(ent,y)));
      System.out.println("  alternateOf(x,y) entailed? "+re.isEntailed(df.getOWLObjectPropertyAssertionAxiom(alt,x,y))+"  (via specializationOf SubPropertyOf alternateOf)");
      System.out.println("  wasDerivedFrom(z,q) entailed? "+re.isEntailed(df.getOWLObjectPropertyAssertionAxiom(der,z,q))+"  wasInfluencedBy(z,q)? "+re.isEntailed(df.getOWLObjectPropertyAssertionAxiom(infl,z,q)));
      re.dispose();
    }
  }
}
