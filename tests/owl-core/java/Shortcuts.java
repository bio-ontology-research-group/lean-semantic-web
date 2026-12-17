import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.io.*;
import java.lang.reflect.Method;
import java.util.*;

/** Expands the Section 9.2.4/9.2.8/9.2.11 shortcuts for OPE = ObjectInverseOf(p) with the OWL API's own
 *  expansion methods, and tries to build, render and re-parse ObjectInverseOf(ObjectInverseOf(p)). */
public class Shortcuts {
  public static void main(String[] a) throws Exception {
    OWLOntologyManager m = OWLManager.createOWLOntologyManager();
    OWLDataFactory df = m.getOWLDataFactory();
    OWLObjectProperty p = df.getOWLObjectProperty(IRI.create("http://example.org/nd#p"));
    OWLObjectProperty q = df.getOWLObjectProperty(IRI.create("http://example.org/nd#q"));
    OWLObjectPropertyExpression invp = df.getOWLObjectInverseOf(p);
    OWLInverseFunctionalObjectPropertyAxiom ifp = df.getOWLInverseFunctionalObjectPropertyAxiom(invp);
    System.out.println("9.2.8  " + ifp + "  asOWLSubClassOfAxiom -> " + ifp.asOWLSubClassOfAxiom());
    OWLInverseObjectPropertiesAxiom inv = df.getOWLInverseObjectPropertiesAxiom(q, invp);
    System.out.println("9.2.4  " + inv + "  asSubObjectPropertyOfAxioms -> " + inv.asSubObjectPropertyOfAxioms());
    OWLSymmetricObjectPropertyAxiom sym = df.getOWLSymmetricObjectPropertyAxiom(invp);
    System.out.println("9.2.11 " + sym + "  asSubPropertyAxioms -> " + sym.asSubPropertyAxioms());
    System.out.println("getInverseProperty(ObjectInverseOf(p)) -> " + invp.getInverseProperty());
    // Try to construct a double inverse through the public factory method, whatever its parameter type.
    Object dbl = null;
    for (Method mt : df.getClass().getMethods()) {
      if (mt.getName().equals("getOWLObjectInverseOf") && mt.getParameterCount()==1) {
        System.out.println("factory signature: " + mt);
        try { dbl = mt.invoke(df, invp); System.out.println("double inverse built: " + dbl); }
        catch (Throwable e) { Throwable c=e; while (c.getCause()!=null) c=c.getCause(); System.out.println("double inverse rejected: " + c.getClass().getSimpleName() + ": " + c.getMessage()); }
      }
    }
    if (dbl != null) {
      OWLOntology o = m.createOntology(IRI.create("http://example.org/nd/dbl"));
      m.addAxiom(o, df.getOWLSymmetricObjectPropertyAxiom((OWLObjectPropertyExpression) dbl));
      StringDocumentTarget t = new StringDocumentTarget();
      m.saveOntology(o, (OWLDocumentFormat) Class.forName(classExists("org.semanticweb.owlapi.formats.FunctionalSyntaxDocumentFormat") ? "org.semanticweb.owlapi.formats.FunctionalSyntaxDocumentFormat" : "org.semanticweb.owlapi.io.OWLFunctionalSyntaxOntologyFormat").getDeclaredConstructor().newInstance(), t);
      String s = t.toString();
      for (String line : s.split("\n")) if (line.contains("Symmetric")) System.out.println("rendered: " + line.trim());
      try { OWLOntology o2 = OWLManager.createOWLOntologyManager().loadOntologyFromOntologyDocument(new StringDocumentSource(s));
            System.out.println("re-parse OK: " + o2.getLogicalAxioms()); }
      catch (Throwable e) { System.out.println("re-parse FAILED: " + e.getClass().getSimpleName()); }
    }
  }
  static boolean classExists(String n) { try { Class.forName(n); return true; } catch (Throwable e) { return false; } }
}
