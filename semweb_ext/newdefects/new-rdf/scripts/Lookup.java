import java.util.*;
public class Lookup {
  static void t(String range, String... tags) {
    try {
      List<Locale.LanguageRange> pri = Locale.LanguageRange.parse(range);
      List<Locale> cands = new ArrayList<>(); for (String s : tags) cands.add(Locale.forLanguageTag(s));
      System.out.println("range=" + range + " parsed=" + pri + " tags=" + Arrays.toString(tags));
      System.out.println("   lookup  -> " + Locale.lookup(pri, cands));
      System.out.println("   basic   -> " + Locale.filter(pri, cands, Locale.FilteringMode.AUTOSELECT_FILTERING));
      System.out.println("   extended-> " + Locale.filter(pri, cands, Locale.FilteringMode.EXTENDED_FILTERING));
    } catch (Exception e) { System.out.println("range=" + range + " ERROR " + e); }
  }
  public static void main(String[] a) {
    t("de-*-DE", "de-DE", "de-AT", "en");
    t("*-CH", "de-CH", "fr-CH", "it-CH");
    t("en-*-US", "en-US", "en-Latn-US");
    t("de-DE", "de-DE", "de-Latn-DE");
  }
}
