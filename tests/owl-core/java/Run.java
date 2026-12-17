import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.*;
import org.semanticweb.owlapi.profiles.*;
import org.semanticweb.owlapi.io.*;
import java.io.File;
import java.util.*;

/** Usage: Run <file.ofn> <reasonerFactoryClass>... ; prints load result, axioms, OWL 2 DL profile, consistency. */
public class Run {
  public static void main(String[] a) throws Exception {
    File f = new File(a[0]);
    System.out.println("#### " + f.getName());
    OWLOntologyManager m = OWLManager.createOWLOntologyManager();
    OWLOntology o;
    try { o = m.loadOntologyFromOntologyDocument(f); }
    catch (Throwable e) { Throwable c=e; while (c.getCause()!=null) c=c.getCause();
      System.out.println("LOAD ERROR: " + e.getClass().getSimpleName() + " / " + c.getClass().getSimpleName() + ": " + String.valueOf(c.getMessage()).split("\n")[0]); return; }
    for (OWLAxiom ax : o.getAxioms()) if (ax.isLogicalAxiom() || ax instanceof OWLDeclarationAxiom) System.out.println("  axiom: " + ax);
    OWLProfileReport r = new OWL2DLProfile().checkOntology(o);
    System.out.println("OWL2DLProfile inProfile=" + r.isInProfile());
    for (OWLProfileViolation v : r.getViolations()) System.out.println("   violation " + v.getClass().getSimpleName() + ": " + v.toString().replaceAll("\\s+"," "));
    for (int i = 1; i < a.length; i++) {
      String rf = a[i]; String name = rf.substring(rf.lastIndexOf('.')+1);
      try {
        OWLReasonerFactory fac;
        Class<?> k = Class.forName(rf);
        try { fac = (OWLReasonerFactory) k.getMethod("getInstance").invoke(null); }
        catch (NoSuchMethodException e) { fac = (OWLReasonerFactory) k.getDeclaredConstructor().newInstance(); }
        OWLReasoner re = fac.createReasoner(o);
        System.out.println(name + " " + re.getReasonerName() + " " + re.getReasonerVersion() + ": consistent=" + re.isConsistent());
        re.dispose();
      } catch (Throwable e) { Throwable c=e; while (c.getCause()!=null) c=c.getCause();
        System.out.println(name + ": EXCEPTION " + c.getClass().getSimpleName() + ": " + String.valueOf(c.getMessage()).split("\n")[0]); }
    }
  }
}
