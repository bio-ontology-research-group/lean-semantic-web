import org.eclipse.rdf4j.rio.*;
import org.eclipse.rdf4j.rio.helpers.*;
import org.eclipse.rdf4j.model.*;
import java.io.*;
import java.util.*;
public class RioCheck {
  public static void main(String[] a) throws Exception {
    boolean verify = a[0].equals("verify");
    for (int i=1;i<a.length;i++) {
      String f=a[i];
      RDFFormat fmt = f.endsWith(".trig")?RDFFormat.TRIG:RDFFormat.TURTLE;
      RDFParser p = Rio.createParser(fmt);
      ParserConfig c = new ParserConfig();
      c.set(BasicParserSettings.VERIFY_DATATYPE_VALUES, verify);
      c.set(BasicParserSettings.FAIL_ON_UNKNOWN_DATATYPES, false);
      c.set(BasicParserSettings.NORMALIZE_DATATYPE_VALUES, false);
      p.setParserConfig(c);
      final List<Statement> st=new ArrayList<>();
      final List<String> warn=new ArrayList<>();
      p.setRDFHandler(new StatementCollector(st));
      p.setParseErrorListener(new ParseErrorListener(){
        public void warning(String m,long l,long c2){warn.add("WARN l"+l+": "+m);}
        public void error(String m,long l,long c2){warn.add("ERROR l"+l+": "+m);}
        public void fatalError(String m,long l,long c2){warn.add("FATAL l"+l+": "+m);}
      });
      try (InputStream in=new FileInputStream(f)) {
        p.parse(in,"http://example.org/base/");
        System.out.println(new File(f).getName()+": OK triples="+st.size()+(verify?" (verify datatypes)":""));
      } catch (Exception e) { System.out.println(new File(f).getName()+": FAIL "+String.valueOf(e.getMessage()).split("\n")[0]); }
      for (String w: warn) System.out.println("   "+w);
    }
  }
}
