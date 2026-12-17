import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.*;
import org.semanticweb.owlapi.profiles.*;
import org.semanticweb.owlapi.io.*;
import org.semanticweb.owlapi.util.OWLOntologyMerger;
import java.io.File;
import java.util.*;

public class Tool {
  static OWLReasonerFactory fac(String n) throws Exception {
    switch (n) {
      case "hermit": return new org.semanticweb.HermiT.ReasonerFactory();
      case "elk": return new org.semanticweb.elk.owlapi.ElkReasonerFactory();
      case "jfact": return new uk.ac.manchester.cs.jfact.JFactFactory();
      case "openllet": return (OWLReasonerFactory) Class.forName("openllet.owlapi.OpenlletReasonerFactory").getMethod("getInstance").invoke(null);
      case "whelk": return new org.geneontology.whelk.owlapi.WhelkOWLReasonerFactory();
    }
    throw new RuntimeException("reasoner "+n);
  }
  public static void main(String[] a) throws Exception {
    String reasoner=null; boolean prof=false, types=false, props=false, unsat=false; List<String> supers=new ArrayList<>(), files=new ArrayList<>(); List<String> sat=new ArrayList<>();
    for (int i=0;i<a.length;i++) {
      switch (a[i]) {
        case "--reasoner": reasoner=a[++i]; break;
        case "--prof": prof=true; break;
        case "--types": types=true; break;
        case "--props": props=true; break;
        case "--unsat": unsat=true; break;
        case "--supers": supers.add(a[++i]); break;
        case "--sat": sat.add(a[++i]); break;
        default: files.add(a[i]);
      }
    }
    OWLOntologyManager m = OWLManager.createOWLOntologyManager();
    OWLOntologyLoaderConfiguration cfg = new OWLOntologyLoaderConfiguration().setMissingImportHandlingStrategy(MissingImportHandlingStrategy.SILENT).setStrict(false);
    // no network: map every unknown import to nothing
    m.getIRIMappers().add(iri -> null);
    for (String f : files) {
      try { m.loadOntologyFromOntologyDocument(new FileDocumentSource(new File(f)), cfg); }
      catch (Exception e) { System.out.println("LOAD ERROR "+f+": "+String.valueOf(e.getMessage()).split("\n")[0]); }
    }
    OWLOntology o = new OWLOntologyMerger(m).createMergedOntology(m, IRI.create("urn:merged"));
    System.out.println("merged axioms="+o.getAxiomCount()+" logical="+o.getLogicalAxiomCount());
    if (System.getenv("DUMP")!=null) for (OWLAxiom ax : o.getAxioms()) if (ax.toString().contains(System.getenv("DUMP"))) System.out.println("AX "+ax);
    if (prof) {
      for (OWLProfile p : new OWLProfile[]{new OWL2DLProfile(), new OWL2ELProfile(), new OWL2RLProfile()}) {
        OWLProfileReport r = p.checkOntology(o);
        System.out.println(p.getName()+": inProfile="+r.isInProfile()+" violations="+r.getViolations().size());
        if (p instanceof OWL2DLProfile) for (OWLProfileViolation v : r.getViolations()) System.out.println("   - "+v.getClass().getSimpleName()+": "+v);
      }
    }
    if (reasoner!=null) {
      try {
        OWLReasoner re = fac(reasoner).createReasoner(o);
        boolean c = re.isConsistent();
        System.out.println(reasoner+": consistent="+c);
        if (c) {
          if (unsat) System.out.println(" unsat classes: "+re.getUnsatisfiableClasses().getEntitiesMinusBottom());
          if (types) for (OWLNamedIndividual i : new TreeSet<>(o.getIndividualsInSignature())) {
            TreeSet<String> ts=new TreeSet<>();
            for (OWLClass k : re.getTypes(i,false).getFlattened()) if(!k.isOWLThing()) ts.add(k.getIRI().toString());
            System.out.println(" TYPES "+i.getIRI()+" : "+ts);
          }
          if (props) for (OWLNamedIndividual i : new TreeSet<>(o.getIndividualsInSignature())) for (OWLObjectProperty p : o.getObjectPropertiesInSignature()) {
            for (OWLNamedIndividual j : re.getObjectPropertyValues(i,p).getFlattened()) {
              if (!o.containsAxiom(m.getOWLDataFactory().getOWLObjectPropertyAssertionAxiom(p,i,j)))
              System.out.println(" INFERRED "+i.getIRI()+" "+p.getIRI()+" "+j.getIRI());
            }
          }
          for (String s : supers) { OWLClass k=m.getOWLDataFactory().getOWLClass(IRI.create(s));
            TreeSet<String> ts=new TreeSet<>(); for (OWLClass x: re.getSuperClasses(k,false).getFlattened()) ts.add(x.getIRI().toString());
            System.out.println(" SUPERS "+s+" : "+ts); }
          for (String s : sat) { OWLClass k=m.getOWLDataFactory().getOWLClass(IRI.create(s)); System.out.println(" SAT "+s+" "+re.isSatisfiable(k)); }
        }
      } catch (Throwable e) { Throwable c=e; while(c.getCause()!=null)c=c.getCause(); System.out.println(reasoner+": EXCEPTION "+c.getClass().getSimpleName()+": "+String.valueOf(c.getMessage()).split("\n")[0]); }
    }
  }
}
