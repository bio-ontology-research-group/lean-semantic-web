import java.time.*;
public class O20Date { public static void main(String[] a){
 for(String v: new String[]{"2027-06-30T16:45:73Z","2027-06-30T16:45:59Z","2027-06-30T16:45:60Z"}){
  try{ System.out.println(v+" Instant.parse -> "+Instant.parse(v)); }catch(Exception e){System.out.println(v+" Instant.parse -> ERROR "+e.getMessage());}
  try{ System.out.println(v+" OffsetDateTime.parse -> "+OffsetDateTime.parse(v)); }catch(Exception e){System.out.println(v+" OffsetDateTime.parse -> ERROR "+e.getMessage());}
 }}}
