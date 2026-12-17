import org.apache.jena.query.*; import org.apache.jena.sparql.core.*; import org.apache.jena.update.*; import org.apache.jena.riot.*; import org.apache.jena.graph.*;
import org.apache.jena.tdb2.TDB2Factory;
import java.nio.file.*; import java.util.*;
// usage: RunJena <mode: map|txnmem|tdb2> <data.trig> <update.ru>
public class RunJena {
  public static void main(String[] a) throws Exception {
    Dataset ds = switch (a[0]) { case "map" -> DatasetFactory.create(); case "txnmem" -> DatasetFactory.createTxnMem(); default -> TDB2Factory.createDataset(); };
    if (!a[1].equals("-")) { ds.begin(org.apache.jena.query.ReadWrite.WRITE); RDFDataMgr.read(ds, a[1]); ds.commit(); ds.end(); }
    String u = Files.readString(java.nio.file.Path.of(a[2]));
    try { ds.begin(org.apache.jena.query.ReadWrite.WRITE); UpdateAction.parseExecute(u, ds); ds.commit(); ds.end(); }
    catch (Exception e) { try{ds.abort();}catch(Exception x){} try{ds.end();}catch(Exception x){} System.out.println("ERROR " + e.getClass().getSimpleName()+": "+String.valueOf(e.getMessage()).replace("\n"," ")); }
    ds.begin(org.apache.jena.query.ReadWrite.READ);
    DatasetGraph dsg = ds.asDatasetGraph(); List<String> q = new ArrayList<>();
    dsg.find().forEachRemaining(x -> q.add((x.getGraph().equals(Quad.defaultGraphIRI)||x.getGraph().equals(Quad.defaultGraphNodeGenerated)?"DEFAULT":x.getGraph().toString())+" "+x.getSubject()+" "+x.getPredicate()+" "+x.getObject()));
    Collections.sort(q); for (String s : q) System.out.println("  "+s.replace("_:","_:b"));
    List<String> g = new ArrayList<>(); dsg.listGraphNodes().forEachRemaining(n -> g.add(n.toString())); Collections.sort(g);
    System.out.println("GRAPHS " + g);
    ds.end();
  }
}
