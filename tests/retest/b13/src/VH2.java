import org.incenp.obofoundry.sssom.*;
import org.incenp.obofoundry.sssom.model.*;
public class VH2 {
  public static void main(String[] a) throws Exception {
    for (ExtraMetadataPolicy p : ExtraMetadataPolicy.values()) for (String f : a) {
      System.out.println("== " + p + " " + f);
      try {
        TSVReader r = new TSVReader(f);
        r.setExtraMetadataPolicy(p);
        MappingSet ms = r.read();
        MappingHasher h = new MappingHasher(HashType.STANDARD);
        for (Mapping m : ms.getMappings()) System.out.println("hash=" + h.hash(m));
      } catch (Throwable t) { System.out.println("ERROR " + t); }
    }
  }
}
