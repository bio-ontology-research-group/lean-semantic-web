import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import java.io.*;
import java.util.*;
/** For each file: anonymous individuals in ObjectPropertyAssertions, how many have >=2 assertions with named individuals
 *  (the pattern the literal third condition rejects when the whole tree has no better node), and n-ary equivalent-property axioms. */
public class Scan {
  public static void main(String[] a) throws Exception {
    for (String fn : a) {
      try {
        OWLOntologyManager m = OWLManager.createOWLOntologyManager();
        OWLOntology o = m.loadOntologyFromOntologyDocument(new org.semanticweb.owlapi.io.FileDocumentSource(new File(fn)), new OWLOntologyLoaderConfiguration().setMissingImportHandlingStrategy(MissingImportHandlingStrategy.SILENT));
        Map<OWLAnonymousIndividual,Integer> named = new HashMap<>(); Set<OWLAnonymousIndividual> anon = new HashSet<>();
        Map<OWLAnonymousIndividual,Set<OWLAnonymousIndividual>> adj = new HashMap<>();
        for (OWLObjectPropertyAssertionAxiom x : o.getAxioms(AxiomType.OBJECT_PROPERTY_ASSERTION)) {
          OWLIndividual s = x.getSubject(), t = x.getObject();
          if (s.isAnonymous()) { anon.add(s.asOWLAnonymousIndividual()); if (!t.isAnonymous()) named.merge(s.asOWLAnonymousIndividual(),1,Integer::sum); }
          if (t.isAnonymous()) { anon.add(t.asOWLAnonymousIndividual()); if (!s.isAnonymous()) named.merge(t.asOWLAnonymousIndividual(),1,Integer::sum); }
          if (s.isAnonymous() && t.isAnonymous()) { adj.computeIfAbsent(s.asOWLAnonymousIndividual(),k->new HashSet<>()).add(t.asOWLAnonymousIndividual()); adj.computeIfAbsent(t.asOWLAnonymousIndividual(),k->new HashSet<>()).add(s.asOWLAnonymousIndividual()); }
        }
        // trees = connected components; literal condition 3 fails for a component iff every member has >=2 named assertions
        Set<OWLAnonymousIndividual> seen = new HashSet<>(); int comps=0, failLit=0, multi=0;
        for (OWLAnonymousIndividual s : anon) { if (!seen.add(s)) continue; comps++; Deque<OWLAnonymousIndividual> q=new ArrayDeque<>(); q.add(s); boolean ok=false;
          while(!q.isEmpty()){ OWLAnonymousIndividual c=q.poll(); if (named.getOrDefault(c,0)<=1) ok=true; for (OWLAnonymousIndividual n: adj.getOrDefault(c,Collections.emptySet())) if (seen.add(n)) q.add(n);} if(!ok) failLit++; }
        for (int v : named.values()) if (v>=2) multi++;
        int eq3=0, eq=0; for (OWLEquivalentObjectPropertiesAxiom x : o.getAxioms(AxiomType.EQUIVALENT_OBJECT_PROPERTIES)) { eq++; if (x.getProperties().size()>=3) eq3++; }
        System.out.println(fn+"\tanonIndsInOPA="+anon.size()+"\ttrees="+comps+"\tanonWith>=2named="+multi+"\ttreesRejectedByLiteralCond3="+failLit+"\teqOPAxioms="+eq+"\teq>=3args="+eq3);
      } catch (Throwable e) { System.out.println(fn+"\tERR "+e.getClass().getSimpleName()); }
    }
  }
}
