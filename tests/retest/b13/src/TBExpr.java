import org.apache.jena.rdf.model.*; import org.apache.jena.riot.*; import org.apache.jena.query.*;
import org.topbraid.shacl.expr.*; import org.topbraid.shacl.engine.ShapesGraph;
import java.net.URI;
public class TBExpr { public static void main(String[] a) throws Exception {
  Model m = RDFDataMgr.loadModel(a[0]);
  Property expr = m.createProperty("http://example.org/expr");
  Resource focus = m.createResource("http://example.org/n");
  final Dataset ds = DatasetFactory.wrap(m);
  final ShapesGraph sg = new ShapesGraph(m);
  NodeExpressionContext ctx = new NodeExpressionContext() {
    public Dataset getDataset() { return ds; }
    public ShapesGraph getShapesGraph() { return sg; }
    public URI getShapesGraphURI() { return URI.create("urn:x-shapes"); }
  };
  for (String id : new String[]{"E1","E2","E3"}) {
    RDFNode e = m.getResource("http://example.org/"+id).getProperty(expr).getObject();
    try {
      NodeExpression ne = NodeExpressionFactory.get().create(e);
      StringBuilder sb = new StringBuilder();
      ne.eval(focus, ctx).forEachRemaining(x -> sb.append(x).append(" "));
      System.out.println(id + ": type=" + ne.getClass().getSimpleName() + " syntax=" + ne.getFunctionalSyntax().replace('\n',' ') + " result={ " + sb + "}");
    } catch (Throwable t) { System.out.println(id + ": ERROR " + t); }
  }
}}
