import java.net.URI;
public class Rel { public static void main(String[] a) throws Exception {
 URI base=new URI("did:example:123456789abcdefghi");
 System.out.println("opaque="+base.isOpaque());
 for (String r: new String[]{"#key-1","?service=files","/path","key-1","../x","path/to","//auth/x"})
   System.out.println("\""+r+"\" java.net.URI.resolve -> "+base.resolve(r)); } }
