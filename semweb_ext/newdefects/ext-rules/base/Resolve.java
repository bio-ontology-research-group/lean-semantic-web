public class Resolve { public static void main(String[] a) throws Exception {
  for (String r : new String[]{"John","Mary"}) System.out.println("java.net.URI " + System.getProperty("java.version") + ": " + new java.net.URI("http://example.com/people#").resolve(r)); } }
