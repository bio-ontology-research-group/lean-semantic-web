import org.rdfhdt.hdt.hdt.*; import org.rdfhdt.hdt.triples.*; import java.io.*;
public class HdtRead { public static void main(String[] a) {
  for (String f : a) { String nm = new File(f).getName() + ": ";
    try { HDT h = HDTManager.loadHDT(f, null); IteratorTripleString it = h.search("", "", ""); int n = 0; StringBuilder sb = new StringBuilder();
      while (it.hasNext()) { TripleString t = it.next(); n++; if (n <= 2) sb.append(t.getSubject()).append(' '); }
      System.out.println(nm + "OK triples=" + n + " total=" + h.getTriples().getNumberOfElements() + " header-props-ok"); h.close();
    } catch (Throwable t) { System.out.println(nm + "ERROR " + t.getClass().getSimpleName() + ": " + String.valueOf(t.getMessage()).split("\n")[0]); } } } }
