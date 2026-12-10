import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.*;
import org.semanticweb.owlapi.io.*;
import org.semanticweb.owlapi.profiles.*;
import java.io.File;
import java.util.*;

/** Usage: Chk file1.ttl [file2.ttl ...] [--ask S|P|O ...] [--ask S|type|C ...]
 *  Loads all files into one ontology, prints OWL 2 DL/EL/RL profile verdicts, then for HermiT and Openllet:
 *  consistency, unsatisfiable classes, and whether each --ask triple is entailed. */
public class Chk {
  public static void main(String[] a) throws Exception {
    List<String> files = new ArrayList<>(), asks = new ArrayList<>();
    for (int i=0;i<a.length;i++){ if (a[i].equals("--ask")) asks.add(a[++i]); else files.add(a[i]); }
    OWLOntologyManager m = OWLManager.createOWLOntologyManager();
    OWLDataFactory df = m.getOWLDataFactory();
    // all files are concatenated and parsed as ONE document, so that triples about properties declared in another file
    // are read with the right (object/data property) interpretation
    StringBuilder sb = new StringBuilder();
    for (String f: files) { sb.append(new String(java.nio.file.Files.readAllBytes(new File(f).toPath()),"UTF-8")).append("\n"); }
    OWLOntologyLoaderConfiguration cfg = new OWLOntologyLoaderConfiguration().setMissingImportHandlingStrategy(MissingImportHandlingStrategy.SILENT).setReportStackTraces(false);
    OWLOntology o = m.loadOntologyFromOntologyDocument(new StringDocumentSource(sb.toString(), IRI.create("urn:chk:merged"), new org.semanticweb.owlapi.formats.TurtleDocumentFormat(), null), cfg);
    System.out.println("loaded "+files+": "+o.getAxiomCount()+" axioms");
    for (OWLProfile p : new OWLProfile[]{new OWL2DLProfile(), new OWL2ELProfile(), new OWL2RLProfile()}) {
      OWLProfileReport r = p.checkOntology(o);
      Map<String,Integer> cnt=new TreeMap<>(); for (OWLProfileViolation v: r.getViolations()) cnt.merge(v.getClass().getSimpleName(),1,Integer::sum);
      System.out.println("profile "+p.getName()+": in="+r.isInProfile()+" "+cnt);
    }
    for (String rf : new String[]{"org.semanticweb.HermiT.ReasonerFactory","openllet.owlapi.OpenlletReasonerFactory"}) {
      String name=rf.substring(rf.lastIndexOf('.')+1);
      try {
        OWLReasonerFactory fac = rf.contains("Openllet")? (OWLReasonerFactory) Class.forName(rf).getMethod("getInstance").invoke(null) : (OWLReasonerFactory) Class.forName(rf).getDeclaredConstructor().newInstance();
        OWLReasoner re = fac.createReasoner(o);
        boolean cons = re.isConsistent();
        System.out.println(name+": consistent="+cons);
        if (cons) {
          Set<OWLClass> un = re.getUnsatisfiableClasses().getEntitiesMinusBottom();
          System.out.println(name+": unsatisfiable classes="+un.size()+(un.size()>0&&un.size()<12? " "+un:""));
          for (String s: asks) {
            String[] t=s.split("\\|"); OWLAxiom ax;
            if (t[1].equals("type")) ax=df.getOWLClassAssertionAxiom(df.getOWLClass(IRI.create(t[2])), df.getOWLNamedIndividual(IRI.create(t[0])));
            else if (t[2].startsWith("dt:")) ax=df.getOWLDataPropertyAssertionAxiom(df.getOWLDataProperty(IRI.create(t[1])), df.getOWLNamedIndividual(IRI.create(t[0])), df.getOWLLiteral(t[2].substring(3), df.getOWLDatatype(IRI.create("http://www.w3.org/2001/XMLSchema#dateTime"))));
            else ax=df.getOWLObjectPropertyAssertionAxiom(df.getOWLObjectProperty(IRI.create(t[1])), df.getOWLNamedIndividual(IRI.create(t[0])), df.getOWLNamedIndividual(IRI.create(t[2])));
            String res; try { res=String.valueOf(re.isEntailed(ax)); } catch (Throwable e){ res="EXC "+e.getClass().getSimpleName(); }
            System.out.println(name+": entails "+s.replaceAll("http://[^|]*[#/]","")+" -> "+res);
          }
        }
        re.dispose();
      } catch (Throwable e){ Throwable c=e; while(c.getCause()!=null)c=c.getCause(); System.out.println(name+": EXC "+c.getClass().getSimpleName()+": "+String.valueOf(c.getMessage()).split("\n")[0]); }
    }
  }
}
