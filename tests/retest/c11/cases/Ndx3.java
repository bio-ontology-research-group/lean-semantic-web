import java.nio.file.*; import java.util.regex.*;
public class Ndx3 { public static void main(String[] a) throws Exception {
  String R = new String(Files.readAllBytes(Paths.get(a[0]))).replaceAll("\n$","");
  System.out.println("Java " + System.getProperty("java.version") + " java.util.regex; regex = " + R);
  Pattern p = Pattern.compile(R);
  for (String v : Files.readAllLines(Paths.get(a[1]))) if(!v.isEmpty()) System.out.println("  " + String.format("%-8s", v) + " matches(): " + p.matcher(v).matches());
}}
