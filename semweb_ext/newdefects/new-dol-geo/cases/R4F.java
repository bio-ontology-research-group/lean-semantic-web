import org.eclipse.rdf4j.model.*; import org.eclipse.rdf4j.model.impl.SimpleValueFactory; import org.eclipse.rdf4j.query.algebra.evaluation.function.geosparql.*;
public class R4F { public static void main(String[] a) throws Exception {
  ValueFactory vf=SimpleValueFactory.getInstance(); IRI dt=vf.createIRI("http://www.opengis.net/ont/geosparql#wktLiteral");
  Literal A=vf.createLiteral("POLYGON((0 0,2 0,2 2,0 2,0 0))",dt), B=vf.createLiteral("POLYGON((1 1,3 1,3 3,1 3,1 1))",dt), P=vf.createLiteral("POINT(1 1)",dt);
  try { System.out.println("sfIntersects(A,B) = "+new SfIntersects().evaluate(vf,A,B)); } catch(Throwable t){ t.printStackTrace(System.out);} 
  try { System.out.println("sfEquals(P,P) = "+new SfEquals().evaluate(vf,P,P)); } catch(Throwable t){ System.out.println(t);} 
  Literal F=vf.createLiteral("POLYGON((10 10,11 10,11 11,10 11,10 10))",dt);
  try { System.out.println("sfDisjoint(A,F) = "+new SfDisjoint().evaluate(vf,A,F)); } catch(Throwable t){ System.out.println(t);} 
  try { System.out.println("sfDisjoint(A,B) = "+new SfDisjoint().evaluate(vf,A,B)); } catch(Throwable t){ System.out.println(t);} 
  try { System.out.println("sfEquals(A,A) = "+new SfEquals().evaluate(vf,A,A)); } catch(Throwable t){ System.out.println(t);} 
  } }
