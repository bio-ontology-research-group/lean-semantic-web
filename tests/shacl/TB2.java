import org.apache.jena.rdf.model.*; import org.apache.jena.riot.*; import org.topbraid.shacl.validation.ValidationUtil;
public class TB2 { public static void main(String[] a) throws Exception {
 Model s=RDFDataMgr.loadModel(a[0]), d=RDFDataMgr.loadModel(a[1]);
 try { Resource r=ValidationUtil.validateModel(d,s,false);
  r.getModel().setNsPrefix("sh","http://www.w3.org/ns/shacl#"); r.getModel().setNsPrefix("ex","http://example.org/");
  RDFDataMgr.write(System.out, r.getModel(), Lang.TURTLE);
 } catch (Throwable t) { String m=String.valueOf(t.getMessage()); System.out.println("ERROR "+t.getClass().getName()+": "+m.substring(0,Math.min(300,m.length()))); }
}}
