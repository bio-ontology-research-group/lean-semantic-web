import json
W="."
def rd(f): return open(f"{W}/outputs/{f}",errors='replace').read().splitlines()
def pick(f, subs, n=8, cut=300):
    L=rd(f); out=[]
    for l in L:
        if any(s in l for s in subs): out.append(l[:cut])
    return "\n".join(out[:n])
def case(f,maxl=40): return "\n".join(open(f"{W}/cases/{f}").read().splitlines()[:maxl])
def impl(tool,ver,beh,out,cl): return {"tool":tool,"version":ver,"behaviour":beh,"output":out,"cluster":cl}
SAX="Saxon-HE"; SV="12.5"; EP="elementpath"; EV="5.1.4"
R={}
# O25
f="SPARQL12-O25"
R[f]={"effect":"uniform","reason":None,
 "input":{"label":"ORDER BY with EXISTS / NOT EXISTS in the sort condition","text":"d.ttl: :a :p 1 ; :flag :yes . :b :p 2 . :c :p 3 ; :flag :yes .\n"+case(f+"/orderby_exists.rq"),"file":"cases/SPARQL12-O25/orderby_exists.rq"},
 "impls":[
  impl("Apache Jena","6.3.0","Evaluates EXISTS per row in the sort condition against the dataset and active graph; sorts a, c, b.",pick(f+".jena.txt",["orderby_exists"]),"A"),
  impl("RDF4J","5.3.2","Same order a, c, b.",pick(f+".rdf4j.txt",["orderby_exists"]),"A"),
  impl("pyoxigraph","0.5.14","Same order a, c, b.",pick(f+".oxigraph.txt",["orderby_exists"]),"A"),
  impl("Comunica query-sparql-rdfjs-lite","5.5.1","Same order a, c, b.",pick(f+".comunica.txt",["orderby_exists"]),"A"),
  impl("rdflib","7.6.0","Crashes with an internal error on any EXISTS inside ORDER BY (an rdflib limitation, not related to the passage).",pick(f+".rdflib.txt",["orderby_exists"],cut=160),"B")],
 "follows_text":None,"difference":None,
 "summary":"Although the OrderBy definition has no dataset or active graph argument, four engines evaluate EXISTS in ORDER BY conditions against the dataset and give the same order; rdflib fails on EXISTS in ORDER BY for an unrelated reason, so the missing arguments are silently supplied."}
# O26
f="SPARQL12-O26"
R[f]={"effect":"constructed","reason":None,
 "input":{"label":"FILTER over an ill-typed integer, negated","text":"data: :a :p \"abc\"^^xsd:integer .\nSELECT ?s WHERE { ?s :p ?v FILTER(!?v) }","file":"cases/SPARQL12-O26/not_bad_int.rq"},
 "impls":[
  impl("RDF4J","5.3.2","Treats the ill-typed integer as having effective boolean value false (SPARQL 1.1 rule), so its negation is true and the row is kept.",pick(f+".rdf4j.txt",["not_bad_int","not_bad_bool","bad_int"]),"A"),
  impl("Apache Jena","6.3.0","Raises an error for the invalid lexical form (SPARQL 1.2 rule); the filter drops the row.",pick(f+".jena.txt",["not_bad_int","not_bad_bool","bad_int"]),"B"),
  impl("pyoxigraph","0.5.14","Raises an error; the row is dropped.",pick(f+".oxigraph.txt",["not_bad_int","not_bad_bool","bad_int"]),"B"),
  impl("Comunica query-sparql-rdfjs-lite","5.5.1","Raises an error; the row is dropped.",pick(f+".comunica.txt",["not_bad_int","not_bad_bool","bad_int"]),"B"),
  impl("rdflib","7.6.0","Mixed: error for the ill-typed integer (row dropped) but old behaviour for the ill-typed boolean (negation true).",pick(f+".rdflib.txt",["not_bad_int","not_bad_bool","bad_int"]),"C")],
 "follows_text":"B",
 "difference":"RDF4J still applies the SPARQL 1.1 rule (invalid lexical form has effective boolean value false), while Jena, Oxigraph and Comunica apply the 1.2 rule (error), and rdflib does a mix.",
 "summary":"The silent change from 'false' to 'error' for invalid lexical forms is visible: under negation the same query keeps the row in RDF4J and drops it in Jena, Oxigraph and Comunica."}
# O27
R["SPARQL12-O27"]={"effect":"untestable","reason":"Purely editorial: a stale section number (22 instead of 21) and references to the SPARQL 1.1 result-format titles; no input to a SPARQL processor can show it. Checked against the saved specification text: the Internet Media Type section is numbered 21, and the conformance text says 'See section 22'.","input":None,"impls":[],"follows_text":None,"difference":None,"summary":"Wrong cross-reference and outdated document titles in the conformance section; no software behaviour depends on them."}
# O29
f="SPARQL12-O29"
R[f]={"effect":"uniform","reason":None,
 "input":{"label":"Triple terms with plain, xsd:string, language and integer objects, serialised as JSON results","text":case(f+"/q.rq"),"file":"cases/SPARQL12-O29/q.rq"},
 "impls":[
  impl("Apache Jena","6.3.0","Writes triple terms as nested objects (type triple, value with subject, predicate, object as full term objects); a string literal object has no datatype member, as in the table.",pick(f+".jena.txt",['"str":','"value": "y"'],n=3),"A"),
  impl("pyoxigraph","0.5.14","Same: nested term objects, no datatype member for xsd:string.",
       __import__('re').search(r'"str":.*?"t1"',rd(f+".oxigraph.txt")[0]).group(0)+" ... "+__import__('re').search(r'"t2":.*?\}\}\}',rd(f+".oxigraph.txt")[0]).group(0)[:260],"A")],
 "follows_text":None,
 "difference":None,
 "summary":"Both engines that can write triple terms in SPARQL results JSON encode the parts recursively as full term objects and, like the table, leave out the datatype for xsd:string literals, unlike example 5.2 which prints it; RDF4J 5.3.2 was left out because it still writes triple terms as urn:rdf4j:triple URIs, an unrelated older design."}
# XPath
def two(f,exprs_s,exprs_e,sb,eb,cl=("A","A")):
    return [impl(SAX,SV,sb,pick(f+".saxon.txt",exprs_s),cl[0]),impl(EP,EV,eb,pick(f+".elementpath.txt",exprs_e),cl[1])]
f="XPATH-FUNCTIONS-O1"
R[f]={"effect":"uniform","reason":None,
 "input":{"label":"cosine of negative zero","text":case(f+"/exprs.txt"),"file":"cases/XPATH-FUNCTIONS-O1/exprs.txt"},
 "impls":two(f,["cos(-0.0e0)","cos(0e0)"],["cos(-0.0e0)","cos(0e0)"],"math:cos of positive or negative zero returns 1 (IEEE cosine), not the argument.","Same: returns 1.0."),
 "follows_text":None,"difference":None,
 "summary":"Both engines return 1 for math:cos(-0.0e0), as the examples and IEEE say, not the argument value that the Notes claim, so the Notes sentence is silently ignored."}
f="XPATH-FUNCTIONS-O3"
R[f]={"effect":"uniform","reason":None,
 "input":{"label":"dayTimeDuration divided by dayTimeDuration and by a number","text":case(f+"/exprs.txt"),"file":"cases/XPATH-FUNCTIONS-O3/exprs.txt"},
 "impls":two(f,["PT10H') div xs:dayTimeDuration('PT2H')  ","instance of xs:decimal","instance of xs:dayTimeDuration  ","PT10H') div 2  "],["PT10H') div xs:dayTimeDuration('PT2H')  ","instance of xs:decimal","instance of xs:dayTimeDuration  ","PT10H') div 2  "],"Duration div duration gives an xs:decimal (5), duration div number gives a duration (PT5H).","Same."),
 "follows_text":None,"difference":None,
 "summary":"Dividing two day-time durations returns a decimal in both engines, matching the function signature and not the 'returns a duration' wording of the summary and rules."}
f="XPATH-FUNCTIONS-O5"
R[f]={"effect":"none","reason":None,
 "input":{"label":"the gYearMonth-equal example, and comparison with an explicit time zone","text":case(f+"/exprs.txt"),"file":"cases/XPATH-FUNCTIONS-O5/exprs.txt"},
 "impls":[impl(SAX,SV,"With implicit time zone set to -05:00: the example returns false; 1986-03 equals 1986-03-05:00 (so the second instant carries the implicit zone).",pick(f+".saxon.txt",["implicit-timezone","\"1986-03\") eq xs:gYearMonth(\"1986-03-05:00","1986-02\") eq"]),"A"),
          impl(EP,EV,"The example also returns false, but elementpath ignores the implicit time zone here: 1986-03 equals 1986-03Z and not 1986-03-05:00 even with the zone set to -05:00 (its own flaw, not related to the passage).",pick(f+".elementpath-tz.txt",["1986-02\") eq","1986-03Z","-05:00"],n=4),"A")],
 "follows_text":None,"difference":None,
 "summary":"The example's result (false) is the same in both engines; the missing time zone on the second printed instant is only a slip in the explanation, and elementpath's different handling of the implicit time zone is an unrelated bug."}
f="XPATH-FUNCTIONS-O6"
R[f]={"effect":"uniform","reason":None,
 "input":{"label":"dateTime, date and time subtraction","text":case(f+"/exprs.txt"),"file":"cases/XPATH-FUNCTIONS-O6/exprs.txt"},
 "impls":two(f,["2001-01-01T00:00:00Z\") - xs:dateTime(\"2000","2000-10-30T06"],["2001-01-01T00:00:00Z\") - xs:dateTime(\"2000","2000-10-30T06"],"Computes first argument minus second: positive when the first is later (P366D, P337DT2H12M).","Same, in seconds (31622400 = 366 days)."),
 "follows_text":None,"difference":None,
 "summary":"Both engines subtract the second argument's instant from the first's, the obvious reading, although the table and the summary literally say 'starting instant of $arg2 and the starting instant of $arg2'."}
f="XPATH-FUNCTIONS-O8"
R[f]={"effect":"uniform","reason":None,
 "input":{"label":"dateTime subtraction across zones, month lengths and year 0","text":case(f+"/exprs.txt"),"file":"cases/XPATH-FUNCTIONS-O8/exprs.txt"},
 "impls":two(f,["2000-03-01T00:00:00Z\") - xs:dateTime(\"2000-02","2001-03-01","-14:00","-0001-01-01"],["2000-03-01T00:00:00Z\") - xs:dateTime(\"2000-02","2001-03-01","-14:00","-0001-01-01"],"Gives the plain elapsed time between the two instants (P29D, P28D, P1DT4H); year -0001 handled as XSD 1.1 (P-731D).","Same elapsed times (2505600 s = 29 days, 2419200 s, 100800 s); year -0001 handled as XSD 1.0 (366 days), a difference of year numbering, not of the algorithm."),
 "follows_text":None,"difference":None,
 "summary":"Appendix E only defines adding a duration, but both engines return the same elapsed time for ordinary dates and zones; only dates before year 1 differ, because of XSD 1.0 versus 1.1 year numbering."}
f="XPATH-FUNCTIONS-O12"
R[f]={"effect":"uniform","reason":None,
 "input":{"label":"cast dateTime with zone -00:30 to date, and the recipe run as XQuery","text":case(f+"/exprs.txt")+"\n--- recipe.xq run in Saxon: -PT30M gives +00:30","file":"cases/XPATH-FUNCTIONS-O12/exprs.txt"},
 "impls":[impl(SAX,SV,"Casting keeps the zone -00:30. The recipe from the specification, run as a query, gives +00:30 for -PT30M.",pick("XPATH-FUNCTIONS-O12.saxon.txt",["-00:30"],n=3)+"\n"+rd("XPATH-FUNCTIONS-O12.saxon-recipe.txt")[0][:120],"A"),
          impl(EP,EV,"Casting keeps the zone -00:30 (-1800 seconds).",pick("XPATH-FUNCTIONS-O12.elementpath.txt",["xs:date(xs:dateTime(\"2000-01-01T00:00:00-00:30\"))","timezone-from-date"],n=2),"A")],
 "follows_text":None,"difference":None,
 "summary":"The recipe in the specification really does turn -00:30 into +00:30 when run, but neither engine casts that way: both keep the correct zone -00:30."}
f="XPATH-FUNCTIONS-O13"
R[f]={"effect":"none","reason":None,
 "input":{"label":"the distinct-values example as printed and with balanced parentheses","text":case(f+"/exprs.txt"),"file":"cases/XPATH-FUNCTIONS-O13/exprs.txt"},
 "impls":two(f,["distinct-values( (xs:float('1.0'), xs:decimal('1.0000000000100000000001', ","count("],["distinct-values( (xs:float('1.0'), xs:decimal('1.0000000000100000000001', ","count("],"The printed expression is a syntax error; the corrected one returns two distinct values.","Same: the printed expression is rejected, the corrected one gives two values."),
 "follows_text":None,"difference":None,
 "summary":"The printed example does not parse in either engine; with the parenthesis fixed both return two distinct values, so the slip is purely typographic."}
f="XPATH-FUNCTIONS-O14"
R[f]={"effect":"none","reason":None,
 "input":{"label":"union type V and its restriction W with a pattern, cast both ways (schema-aware)","text":case(f+"/schema.xsd")+"\n"+case(f+"/exprs.txt"),"file":"cases/XPATH-FUNCTIONS-O14/exprs.txt"},
 "impls":[impl(EP+" with xmlschema","5.1.4 / 4.3.2","\"123\" cast as V succeeds (123); \"123\" cast as W fails on the pattern, as the example intends for W.",pick(f+".elementpath.txt",['"123" cast as t:V','"123" cast as t:W','"123" castable'],n=4,cut=140),"A")],
 "follows_text":None,"difference":None,
 "summary":"Only one schema-aware engine was available (Saxon-HE has no user-defined schema types); it confirms that the error in the example belongs to W and not V, so the example's wrong type name is a typo."}
f="XPATH-FUNCTIONS-O15"
R[f]={"effect":"none","reason":None,
 "input":{"label":"xs:date with time zone +8:00 versus +08:00","text":case(f+"/exprs.txt"),"file":"cases/XPATH-FUNCTIONS-O15/exprs.txt"},
 "impls":two(f,["+8:00\")  =>","+08:00\")  =>","timezone-from-date"],["+8:00\")  =>","+08:00\")  =>","timezone-from-date"],"Rejects 2005-02-28+8:00 as invalid (zone hour needs two digits), accepts +08:00 and gives PT8H.","Same: rejects +8:00, accepts +08:00, zone 28800 seconds."),
 "follows_text":None,"difference":None,
 "summary":"Both engines reject the example's lexical form 2005-02-28+8:00 and accept +08:00, so only the printed example is wrong."}
json.dump(R,open("<work>/defectdata/tests/c27.json","w"),indent=1,ensure_ascii=False)
for k,v in R.items():
    print(k,v["effect"])
    for i in v["impls"]: print("  ",i["tool"],"|",i["output"].replace("\n"," // ")[:200])
