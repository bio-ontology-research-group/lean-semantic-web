import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.*;
import org.semanticweb.owlapi.profiles.*;
import org.semanticweb.owlapi.io.*;
import java.io.File;
import java.util.*;

public class Tools {
  public static void main(String[] a) throws Exception {
    String f = a[0]; String which = a.length>1? a[1] : "all";
    OWLOntologyManager m = OWLManager.createOWLOntologyManager();
    OWLOntologyLoaderConfiguration cfg = new OWLOntologyLoaderConfiguration();
    if (a.length>2 && a[2].equals("strict")) cfg = cfg.setStrict(true);
    OWLOntology o;
    try { o = m.loadOntologyFromOntologyDocument(new FileDocumentSource(new File(f)), cfg); }
    catch (Exception e) { System.out.println("LOAD ERROR: "+e.getClass().getSimpleName()+": "+String.valueOf(e.getMessage()).split("\n")[0]); return; }
    System.out.println("loaded; axioms="+o.getAxiomCount()+" logical="+o.getLogicalAxiomCount());
    OWLProfileReport r = new OWL2DLProfile().checkOntology(o);
    System.out.println("OWL2DL in profile: "+r.isInProfile()+" violations="+r.getViolations().size());
    Map<String,Integer> cnt = new TreeMap<>();
    for (OWLProfileViolation v : r.getViolations()) cnt.merge(v.getClass().getSimpleName(),1,Integer::sum);
    System.out.println("  by type: "+cnt);
    for (String rf : new String[]{"org.semanticweb.HermiT.ReasonerFactory","openllet.owlapi.OpenlletReasonerFactory","org.semanticweb.owlapi.reasoner.structural.StructuralReasonerFactory"}) {
      String name = rf.substring(rf.lastIndexOf('.')+1);
      try {
        OWLReasonerFactory fac = rf.contains("OpenlletReasonerFactory")? (OWLReasonerFactory) Class.forName(rf).getMethod("getInstance").invoke(null) : (OWLReasonerFactory) Class.forName(rf).getDeclaredConstructor().newInstance();
        long t=System.currentTimeMillis();
        OWLReasoner re = fac.createReasoner(o);
        boolean cons = re.isConsistent();
        int unsat = cons? re.getUnsatisfiableClasses().getEntitiesMinusBottom().size() : -1;
        System.out.println(name+": consistent="+cons+" unsatClasses="+unsat+" ms="+(System.currentTimeMillis()-t));
        if (cons && unsat>0) System.out.println("   unsat: "+re.getUnsatisfiableClasses().getEntitiesMinusBottom());
        re.dispose();
      } catch (Throwable e) {
        Throwable c = e; while (c.getCause()!=null) c=c.getCause();
        System.out.println(name+": EXCEPTION "+c.getClass().getSimpleName()+": "+String.valueOf(c.getMessage()).split("\n")[0]);
      }
    }
  }
}
