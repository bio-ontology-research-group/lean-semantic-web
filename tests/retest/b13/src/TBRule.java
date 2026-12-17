import org.apache.jena.rdf.model.*; import org.apache.jena.riot.*; import org.apache.jena.query.*;
import org.topbraid.shacl.rules.RuleUtil; import org.topbraid.jenax.progress.ProgressMonitor;
public class TBRule { public static void main(String[] a) throws Exception {
  Model m = RDFDataMgr.loadModel(a[0]);
  Model inferred = ModelFactory.createDefaultModel();
  try {
    RuleUtil.executeRules(m, m, inferred, (ProgressMonitor) null);
    inferred.write(System.out, "TTL");
  } catch (Throwable t) { t.printStackTrace(System.out); }
}}
