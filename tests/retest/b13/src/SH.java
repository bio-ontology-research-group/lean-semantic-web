import org.incenp.obofoundry.sssom.*;
import org.incenp.obofoundry.sssom.model.*;
import java.util.*;
public class SH {
  public static void main(String[] a) throws Exception {
    double[] v = {0.0625, -0.0625, 0.3125, -0.3125, 0.7835, -0.7835, 0.7832, -0.7832, 0.7836, -0.7836, 0.5, 0.1875, -0.1875};
    List<Mapping> ms = new ArrayList<>();
    for (int i = 0; i < v.length; i++) {
      ms.add(Mapping.builder().subjectId("http://example.org/s"+i).predicateId("http://www.w3.org/2004/02/skos/core#exactMatch")
        .objectId("http://example.org/o"+i).mappingJustification("https://w3id.org/semapv/vocab/LexicalMatching").similarityScore(v[i]).build());
    }
    MappingHasher h = new MappingHasher(HashType.STANDARD);
    for (int i = 0; i < v.length; i++) System.out.println("similarity_score=" + v[i] + " hash=" + h.hash(ms.get(i)));
    System.out.println("-- TSV writer output");
    Map<String,String> cm = new HashMap<>();
    MappingSet set = MappingSet.builder().mappingSetId("https://example.org/sets/x").license("https://creativecommons.org/licenses/by/4.0/").mappings(ms).curieMap(cm).build();
    try { new TSVWriter(System.out).write(set); } catch (Throwable t) { System.out.println("WRITE ERROR " + t); }
  }
}
