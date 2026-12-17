import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.*;
import org.semanticweb.owlapi.io.*;
import org.semanticweb.owlapi.util.OWLOntologyMerger;
import java.io.File;
import java.util.*;

// usage: Ent <reasoner: hermit|elk|jfact> <file>... -- <check>...
// check forms:  type:<ind>:<class>   op:<ind>:<prop>:<ind>   sat:<class>   unsat   consistent
public class Ent {
  public static void main(String[] a) throws Exception {
    String rn = a[0]; List<String> files = new ArrayList<>(), checks = new ArrayList<>(); boolean ck=false;
    for (int i=1;i<a.length;i++) { if (a[i].equals("--")) { ck=true; continue; } (ck?checks:files).add(a[i]); }
    OWLOntologyManager m = OWLManager.createOWLOntologyManager();
    OWLOntologyLoaderConfiguration cfg = new OWLOntologyLoaderConfiguration().setMissingImportHandlingStrategy(MissingImportHandlingStrategy.SILENT).setStrict(false);
    m.getIRIMappers().add(iri -> null);
    for (String f : files) {
      try { m.loadOntologyFromOntologyDocument(new FileDocumentSource(new File(f)), cfg); System.out.println("loaded "+f); }
      catch (Exception e) { System.out.println("LOAD ERROR "+f+": "+String.valueOf(e.getMessage()).split("\n")[0]); }
    }
    OWLOntology o = new OWLOntologyMerger(m).createMergedOntology(m, IRI.create("urn:merged"));
    System.out.println("merged axioms="+o.getAxiomCount()+" logical="+o.getLogicalAxiomCount());
    OWLDataFactory df = m.getOWLDataFactory();
    OWLReasonerFactory rf;
    switch (rn) { case "hermit": rf = new org.semanticweb.HermiT.ReasonerFactory(); break;
      case "elk": rf = new org.semanticweb.elk.owlapi.ElkReasonerFactory(); break;
      default: rf = new uk.ac.manchester.cs.jfact.JFactFactory(); }
    OWLReasoner re = rf.createReasoner(o);
    for (String c : checks) {
      String[] p = c.split(" ");
      try {
        switch (p[0]) {
          case "consistent": System.out.println(rn+" consistent="+re.isConsistent()); break;
          case "unsat": System.out.println(rn+" unsatisfiable classes="+re.getUnsatisfiableClasses().getEntitiesMinusBottom()); break;
          case "sat": System.out.println(rn+" sat("+p[1]+")="+re.isSatisfiable(df.getOWLClass(IRI.create(p[1])))); break;
          case "type": System.out.println(rn+" entailed "+c+" = "+re.isEntailed(df.getOWLClassAssertionAxiom(df.getOWLClass(IRI.create(p[2])), df.getOWLNamedIndividual(IRI.create(p[1]))))); break;
          case "op": System.out.println(rn+" entailed "+c+" = "+re.isEntailed(df.getOWLObjectPropertyAssertionAxiom(df.getOWLObjectProperty(IRI.create(p[2])), df.getOWLNamedIndividual(IRI.create(p[1])), df.getOWLNamedIndividual(IRI.create(p[3]))))); break;
          case "subcl": System.out.println(rn+" entailed "+c+" = "+re.isEntailed(df.getOWLSubClassOfAxiom(df.getOWLClass(IRI.create(p[1])), df.getOWLClass(IRI.create(p[2]))))); break;
          case "types": { TreeSet<String> ts=new TreeSet<>(); for (OWLClass k: re.getTypes(df.getOWLNamedIndividual(IRI.create(p[1])),false).getFlattened()) ts.add(k.getIRI().toString()); System.out.println(rn+" types("+p[1]+")="+ts); break; }
        }
      } catch (Throwable e) { Throwable t=e; while(t.getCause()!=null)t=t.getCause(); System.out.println(rn+" ERROR in '"+c+"': "+t.getClass().getSimpleName()+": "+String.valueOf(t.getMessage()).split("\n")[0]); }
    }
  }
}
