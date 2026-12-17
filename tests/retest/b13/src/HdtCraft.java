import org.rdfhdt.hdt.util.crc.CRC16;
import java.io.*; import java.nio.file.*; import java.util.*;
public class HdtCraft {
  static int find(byte[] d, String s) { byte[] p = s.getBytes(java.nio.charset.StandardCharsets.ISO_8859_1); outer: for (int i = 0; i + p.length <= d.length; i++) { for (int j = 0; j < p.length; j++) if (d[i+j] != p[j]) continue outer; return i; } return -1; }
  public static void main(String[] a) throws Exception {
    byte[] d = Files.readAllBytes(Paths.get(a[0]));
    int start = find(d, "$HDT\u0004<http://purl.org/HDT/hdt#triplesBitmap>");
    int fmtEnd = start + 5; while (d[fmtEnd] != 0) fmtEnd++;               // end of format string
    int propEnd = fmtEnd + 1; while (d[propEnd] != 0) propEnd++;          // end of properties string
    String origProps = new String(d, fmtEnd + 1, propEnd - fmtEnd - 1, "ISO-8859-1");
    CRC16 c = new CRC16(); c.update(d, start, propEnd + 1 - start);
    System.out.println("original properties='" + origProps + "' stored CRC16=" + String.format("%02X%02X", d[propEnd+1], d[propEnd+2]) + " computed=" + String.format("%04X", c.getValue()));
    String[][] variants = {
      {"v0_original", origProps},
      {"v1_colon_scheme", "order:1;"},
      {"v2_end_terminator", origProps + "$END"},
      {"v3_user_prop_named_END", origProps + "$END=x;"},
      {"v4_value_with_semicolon", origProps + "note=a;b;"},
      {"v5_value_with_equals", origProps + "note=a=b;"},
      {"v6_colon_in_value", origProps + "note=http://x.org/;"},
      {"v7_empty_options", ""},
    };
    for (String[] v : variants) {
      ByteArrayOutputStream o = new ByteArrayOutputStream();
      o.write(d, 0, fmtEnd + 1);
      o.write(v[1].getBytes("ISO-8859-1")); o.write(0);
      byte[] ci = o.toByteArray();
      byte[] ciOnly = Arrays.copyOfRange(ci, start, ci.length);
      CRC16 k = new CRC16(); k.update(ciOnly, 0, ciOnly.length);
      long val = k.getValue();
      o.write((int)(val & 0xff)); o.write((int)((val >> 8) & 0xff));
      o.write(d, propEnd + 3, d.length - (propEnd + 3));
      Files.write(Paths.get(a[1] + "/" + v[0] + ".hdt"), o.toByteArray());
    }
  }
}
