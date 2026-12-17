import org.eclipse.rdf4j.model.*; import org.eclipse.rdf4j.model.impl.SimpleValueFactory; import org.eclipse.rdf4j.query.algebra.evaluation.function.geosparql.*;
public class O13R4 { public static void main(String[] a) throws Exception {
  ValueFactory vf=SimpleValueFactory.getInstance(); IRI dt=vf.createIRI("http://www.opengis.net/ont/geosparql#wktLiteral");
  String crs="<http://www.opengis.net/def/crs/OGC/1.3/CRS84>";
  String[][] v={{"nospace",crs+"POINT(1 1)"},{"onespace",crs+" POINT(1 1)"},{"twospaces",crs+"  POINT(1 1)"},{"tab",crs+"\tPOINT(1 1)"},{"newline",crs+"\nPOINT(1 1)"},{"noiri","POINT(1 1)"},{"leadingspace_noiri"," POINT(1 1)"}};
  Literal poly=vf.createLiteral("POLYGON((0 0,2 0,2 2,0 2,0 0))",dt);
  for (String[] x: v) { try { Literal p=vf.createLiteral(x[1],dt); System.out.println(x[0]+" :: sfIntersects(point, polygon) = "+new SfIntersects().evaluate(vf,p,poly)); } catch(Throwable t){ System.out.println(x[0]+" :: "+t); } }
  } }
