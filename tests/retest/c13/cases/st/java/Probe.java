import com.janeirodigital.shapetrees.client.okhttp.*;
import com.janeirodigital.shapetrees.core.validation.*;
import okhttp3.*;
import java.net.URL;
public class Probe {
  public static void main(String[] a) throws Exception {
    String base=a[0]; String mode=a[1]; String path=a[2];
    OkHttpClient c=OkHttpClientFactoryManager.getFactory().getOkHttpClient();
    ShapeTreeContext ctx=new ShapeTreeContext(null);
    try {
      if (mode.equals("discover")) {
        ShapeTreeManager m=OkHttpShapeTreeClient.discover(c,ctx,new URL(base+path));
        System.out.println("discover "+path+" -> "+(m==null?"null (treated as NOT managed)":"manager with "+m.getAssignments().size()+" assignment(s) (treated as managed)"));
      } else {
        Response r=OkHttpShapeTreeClient.plant(c,ctx,new URL(base+path),new URL(base+"/st/tree"),null);
        System.out.println("plant "+path+" -> HTTP "+r.code()+" "+r.message());
      }
    } catch (Exception e) { System.out.println(mode+" "+path+" -> EXCEPTION "+e.getClass().getSimpleName()+": "+e.getMessage()); }
    System.exit(0);
  }
}
