import java.net.URI;
public class F5 { public static void main(String[] a) throws Exception {
 URI u=new URI("https://controller.example/123#key-456"); String doc="https://controller.example/123";
 System.out.println("java URI.getFragment(): \""+u.getFragment()+"\" -> doc id + fragment = "+doc+u.getFragment()); } }
