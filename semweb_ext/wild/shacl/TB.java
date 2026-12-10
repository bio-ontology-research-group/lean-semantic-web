import org.apache.jena.rdf.model.*; import org.apache.jena.riot.*; import org.topbraid.shacl.validation.ValidationUtil;
public class TB { public static void main(String[] a) throws Exception {
 Model s=RDFDataMgr.loadModel(a[0]), d=RDFDataMgr.loadModel(a[1]);
 try { Resource r=ValidationUtil.validateModel(d,s,false);
  System.out.println("conforms="+r.getProperty(r.getModel().createProperty("http://www.w3.org/ns/shacl#conforms")).getBoolean());
  r.getModel().listSubjectsWithProperty(r.getModel().createProperty("http://www.w3.org/ns/shacl#focusNode")).forEachRemaining(x->System.out.println(" result "+x.getProperty(r.getModel().createProperty("http://www.w3.org/ns/shacl#value"))+" "+x.getProperty(r.getModel().createProperty("http://www.w3.org/ns/shacl#resultMessage"))));
 } catch (Throwable t) { System.out.println("ERROR "+t.getClass().getName()+": "+String.valueOf(t.getMessage()).substring(0,Math.min(200,String.valueOf(t.getMessage()).length()))); }
}}
