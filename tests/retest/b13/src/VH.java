import org.incenp.obofoundry.sssom.*;
import org.incenp.obofoundry.sssom.model.*;
public class VH {
  public static void main(String[] a) throws Exception {
    for (String f : a) {
      System.out.println("== " + f);
      try {
        TSVReader r = new TSVReader(f);
        MappingSet ms = r.read();
        MappingHasher h = new MappingHasher(HashType.STANDARD);
        for (Mapping m : ms.getMappings()) System.out.println("hash=" + h.hash(m));
      } catch (Throwable t) { System.out.println("ERROR " + t); }
    }
  }
}
