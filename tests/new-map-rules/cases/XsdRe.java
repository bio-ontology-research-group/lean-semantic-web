import org.apache.xerces.impl.xpath.regex.RegularExpression;
import java.nio.file.*; import java.util.*;
public class XsdRe { public static void main(String[] a) throws Exception {
 for (String l: Files.readAllLines(Paths.get(a[0]))) { String[] p=l.split("\t",2);
  try { RegularExpression r=new RegularExpression(p[1],"X"); System.out.println(p[0]+"\tCOMPILES\t"+r.matches("http://www.example.com/x")); }
  catch (Exception e) { System.out.println(p[0]+"\tERROR\t"+e.getClass().getSimpleName()+": "+e.getMessage().replace("\n"," ").substring(0,Math.min(90,e.getMessage().length()))); } } } }
