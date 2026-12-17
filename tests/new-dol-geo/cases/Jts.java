import org.locationtech.jts.geom.*; import org.locationtech.jts.io.WKTReader;
public class Jts { 
  static void t(String name, String w1, String w2, String... pats) throws Exception {
    WKTReader rd=new WKTReader(); Geometry g1=rd.read(w1), g2=rd.read(w2); IntersectionMatrix m=g1.relate(g2);
    StringBuilder sb=new StringBuilder(name+" :: matrix="+m);
    for (String p: pats) { try { sb.append("  pattern "+p+" -> "+m.matches(p)); } catch (Throwable e) { sb.append("  pattern "+p+" -> EXCEPTION "+e.getClass().getSimpleName()+": "+e.getMessage()); } }
    System.out.println(sb); }
  public static void main(String[] a) throws Exception {
    String A="POLYGON((0 0,2 0,2 2,0 2,0 0))", B="POLYGON((1 1,3 1,3 3,1 3,1 1))", F="POLYGON((10 10,11 10,11 11,10 11,10 10))";
    t("equals_point_point","POINT(1 1)","POINT(1 1)","TFFFTFFFT");
    t("equals_polygon_same",A,A,"TFFFTFFFT");
    t("intersects_overlapping_polygons",A,B,"FT*******","F**T*****","F***T****");
    t("disjoint_far_polygons",A,F,"FF**FF****","FF*FF****");
    t("within_equal_polygons",A,A,"T*F**F***","TFFTFFTTT","TFFTTFTTT");
    t("multipolygon_area_dummy","MULTIPOLYGON(((0 0,1 0,1 1,0 1,0 0)),((5 5,6 5,6 6,5 6,5 5)))","POINT(0 0)");
    System.out.println("JTS area of that MULTIPOLYGON = "+new WKTReader().read("MULTIPOLYGON(((0 0,1 0,1 1,0 1,0 0)),((5 5,6 5,6 6,5 6,5 5)))").getArea());
  } }
