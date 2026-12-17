import org.eclipse.rdf4j.model.*; import org.eclipse.rdf4j.model.impl.SimpleValueFactory; import org.eclipse.rdf4j.query.algebra.evaluation.function.geosparql.*;
import org.locationtech.jts.io.WKTReader; import org.locationtech.jts.geom.*; import java.nio.file.*;
public class O9R4 { public static void main(String[] a) throws Exception {
  ValueFactory vf=SimpleValueFactory.getInstance(); IRI dt=vf.createIRI("http://www.opengis.net/ont/geosparql#wktLiteral");
  for (String line: Files.readAllLines(Paths.get(a[0]))) { String[] c=line.split("\t"); String n=c[0], f=c[1], x=c[2], y=c[3];
    Literal X=vf.createLiteral(x,dt), Y=vf.createLiteral(y,dt); String r;
    try { Object fn = Class.forName("org.eclipse.rdf4j.query.algebra.evaluation.function.geosparql."+Character.toUpperCase(f.charAt(0))+f.substring(1)).getDeclaredConstructor().newInstance();
      r=String.valueOf(((org.eclipse.rdf4j.query.algebra.evaluation.function.Function)fn).evaluate(vf,X,Y)); } catch(Throwable t){ r="EXC "+t; }
    Geometry g1=new WKTReader().read(x), g2=new WKTReader().read(y);
    System.out.println("RDF4J "+n+" "+f+" = "+r+"   | JTS relate matrix = "+g1.relate(g2).toString()+" overlaps="+g1.overlaps(g2)+" crosses="+g1.crosses(g2));
  } } }
