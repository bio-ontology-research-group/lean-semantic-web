import java.util.regex.*;
public class O24 { public static void main(String[] a){
 Pattern p=Pattern.compile("(([^:/\\?\\.]+):)?(//)?([^:/\\?#@]+)(:([0-9]+))?");
 for(String v:new String[]{"localhost:8080","http://localhost:8080","example.com:8080","http://example.com:8080","*.example.org:8080"}){
  Matcher m=p.matcher(v); System.out.println(v+" -> "+(m.matches()?"scheme="+m.group(2)+" host="+m.group(4)+" port="+m.group(6):"NO FULL MATCH"));}}}
