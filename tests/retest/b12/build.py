import json,os
W='$DATA/semweb-audit-scratch/retest/b12/'
def rd(p,a=0,b=8):
    L=open(W+p,errors='replace').read().split('\n'); L=[l for l in L if l.strip()]
    return '\n'.join(l[:220] for l in L[a:b])
def pick(p,*keys):
    t=open(W+p,errors='replace').read()
    import re
    L=[l[:220] for l in re.split(r'\n|(?<=match) (?=http)|(?<=no) (?=http)',t) if l.strip()]
    return '\n'.join(l for l in L if any(k in l for k in keys))
def inp(label,f,maxl=40):
    t=open(W+f).read().rstrip(); L=t.split('\n')
    return {"label":label,"text":'\n'.join(L[:maxl]),"file":f}
out={}
out['POWDER-O24']={"effect":"follows","reason":None,
 "input":{"label":"IRI pattern value without scheme, parsed with the FORMAL 4.2.2 expression","text":"includeiripattern: localhost:8080\nregex: (([^:/\\?\\.]+):)?(//)?([^:/\\?#@]+)(:([0-9]+))?","file":"cases/POWDER.powder.xml, cases/o24.py"},
 "impls":[
 {"tool":"Python re","version":"3.12.12","behaviour":"Reads localhost:8080 as scheme localhost and host 8080; example.com:8080 is read correctly.","output":rd('outputs/POWDER-O24.python-re.txt',0,3),"cluster":"A"},
 {"tool":"Java regex","version":"OpenJDK 21.0.11","behaviour":"Same split: scheme localhost, host 8080.","output":rd('outputs/POWDER-O24.java-regex.txt',0,3),"cluster":"A"},
 {"tool":"JavaScript RegExp","version":"Node 20.19.2","behaviour":"Same split: scheme localhost, host 8080.","output":rd('outputs/POWDER-O24.node.txt',0,3),"cluster":"A"},
 {"tool":"Saxon-HE (XQuery analyze-string)","version":"12.5","behaviour":"Same split: scheme localhost, host 8080.","output":open(W+'outputs/POWDER-O24.saxon.txt').read()[:200],"cluster":"A"},
 {"tool":"POWDER reference stylesheet (powder2powderS stage 1) on Saxon-HE","version":"12.5","behaviour":"Turns includeiripattern localhost:8080 into the broken expression with scheme localhost and host 8080 (and an unbalanced bracket).","output":rd('outputs/POWDER.powder2base.saxon.xml',1,2),"cluster":"A"}],
 "follows_text":"A","difference":None,
 "summary":"Every regex engine, and the W3C reference stylesheet, reads the pattern localhost:8080 as scheme localhost with host 8080, exactly as the formal expression says, so a host-plus-port pattern without a scheme cannot be written."}
out['POWDER-O5']={"effect":"uniform","reason":None,
 "input":{"label":"Regex the reference stylesheet produces for includehosts example.com, tried on look-alike hosts","text":"includehosts: example.com\nregex: ://(([^/\\?#]*)@)?([^:/\\?#@]+\\.)?(example\\.com)(:([0-9]+))?/\ntry: http://badexample.com/ , http://www.example.com/","file":"cases/pw.tsv, cases/pw.urls"},
 "impls":[
 {"tool":"Python re","version":"3.12.12","behaviour":"badexample.com is not matched; www.example.com is.","output":pick('outputs/POWDER-O5.python-re.txt','badexample','http://www.example.com/'),"cluster":"A"},
 {"tool":"Java regex","version":"OpenJDK 21.0.11","behaviour":"Same: badexample.com is not matched.","output":pick('outputs/POWDER-O5.java-regex.txt','badexample','http://www.example.com/'),"cluster":"A"},
 {"tool":"Saxon-HE (fn:matches)","version":"12.5","behaviour":"Same: badexample.com is not matched.","output":pick('outputs/POWDER-O5.saxon.txt','badexample','http://www.example.com/'),"cluster":"A"}],
 "follows_text":None,"difference":None,
 "summary":"The regular expression that the formal part prescribes for hosts matches whole dot-separated host parts, so badexample.com is rejected even though the grouping text says the host component only has to end with the listed string."}
out['POWDER-O6']={"effect":"follows","reason":None,
 "input":{"label":"Regex for includeiripattern example.com, compared with the one for includehosts example.com","text":"includeiripattern: example.com  ->  ^[A-Za-z]+://([^:/\\?#@]+\\.)*example.com(:[0-9]+)?\nincludehosts: example.com  ->  ://(([^/\\?#]*)@)?([^:/\\?#@]+\\.)?(example\\.com)(:([0-9]+))?/\ntry: http://example.com.evil.net/","file":"cases/pw.tsv, cases/pw.urls"},
 "impls":[
 {"tool":"Python re","version":"3.12.12","behaviour":"The iripattern expression matches example.com.evil.net, the hosts expression does not, so the two are not equivalent.","output":pick('outputs/POWDER-O6.python-re.txt','evil.net/\t'),"cluster":"A"},
 {"tool":"Java regex","version":"OpenJDK 21.0.11","behaviour":"Same: iripattern matches the look-alike host.","output":pick('outputs/POWDER-O6.java-regex.txt','evil.net/\t'),"cluster":"A"},
 {"tool":"Saxon-HE (fn:matches)","version":"12.5","behaviour":"Same: iripattern matches the look-alike host.","output":pick('outputs/POWDER-O6.saxon.txt','example.com.evil.net'),"cluster":"A"},
 {"tool":"POWDER reference stylesheet (stage 1) on Saxon-HE","version":"12.5","behaviour":"Emits the iripattern expression with a stray closing bracket, which XPath rejects as a regular expression.","output":rd('outputs/POWDER.powder2base.saxon.xml',3,4),"cluster":"A"}],
 "follows_text":"A","difference":None,
 "summary":"The expression the formal part gives for includeiripattern has no boundary after the host, so example.com.evil.net is accepted, and the stylesheet's output for it is not even a valid regular expression; hosts and iripattern are therefore not equivalent as the grouping text claims."}
ct=lambda f:open(W+f).read()
out['RML-O14']={"effect":"constructed","reason":None,
 "input":inp("Mapping with rml:serialization (JSON-LD) on the logical target, on the target, or both","cases/RML-O14-target.rml.ttl"),
 "impls":[
 {"tool":"CARML (carml-app-rdf4j jar)","version":"1.5.0 (CARML 1.0.0), Java 25","behaviour":"Writes JSON-LD whether the serialization is on the logical target, on the target or on both.","output":rd('outputs/RML-O14-target.carml.txt',0,6),"cluster":"A"},
 {"tool":"RMLMapper","version":"8.1.0-r380","behaviour":"Uses the serialization only when it sits on the logical target; on the target alone it is ignored and N-Quads is written.","output":rd('outputs/RML-O14-target.rmlmapper.txt',0,3),"cluster":"B"}],
 "follows_text":None,"difference":"CARML accepts rml:serialization on either node, while RMLMapper follows the property table and reads it only from the logical target.",
 "summary":"With the serialization format written on the Target (as the text of 4.2 says) RMLMapper ignores it and writes N-Quads, while CARML honours it; both honour it on the LogicalTarget (as the table and examples say)."}
out['RML-O28']={"effect":"constructed","reason":None,
 "input":inp("Object map with two lexical forms and a language map with two tags","cases/RML-O28.rml.ttl"),
 "impls":[
 {"tool":"CARML (carml-app-rdf4j jar)","version":"1.5.0 (CARML 1.0.0), Java 25","behaviour":"Builds the Cartesian product of values and tags: four language-tagged literals.","output":rd('outputs/RML-O28.carml.txt',0,5),"cluster":"A"},
 {"tool":"RMLMapper","version":"8.1.0-r380","behaviour":"Uses only the first language tag for every value: two literals.","output":rd('outputs/RML-O28.rmlmapper.txt',0,5),"cluster":"B"}],
 "follows_text":None,"difference":"CARML follows the product rule of section 8.5, RMLMapper follows the single-tag wording of section 12.2.",
 "summary":"With two values and two language tags, CARML produces all four combinations while RMLMapper produces only two, using the first tag, so the two readings of the text lead to different graphs."}
out['RML-O33']={"effect":"none","reason":None,
 "input":inp("Condition rml-fn:isNull on a null, an empty, a missing and an ordinary value","cases/RML-O33.rml.ttl",40),
 "impls":[
 {"tool":"RMLMapper (legacy function syntax, idlab isNull)","version":"8.1.0-r380","behaviour":"The function does receive null and missing values and answers true for them; empty string gives false, an ordinary value false.","output":rd('outputs/RML-O33-legacy.rmlmapper.txt',0,5),"cluster":"A"},
 {"tool":"RMLMapper (rml:condition with rml-fn:isNull)","version":"8.1.0-r380","behaviour":"Ignores rml:condition altogether; even a function name that does not exist gives the same triples, so it says nothing about nulls.","output":rd('outputs/RML-O33.rmlmapper.txt',0,5),"cluster":"B"},
 {"tool":"CARML (carml-app-rdf4j jar)","version":"1.5.0 (CARML 1.0.0), Java 25","behaviour":"Stops with an error: the built-in function rml-fn:isNull is not registered.","output":rd('outputs/RML-O33.carml.txt',0,1),"cluster":"C"}],
 "follows_text":None,"difference":"The only engine that can run an isNull function passes nulls to it; the others do not implement the spec's built-in function or the condition.",
 "summary":"Dropping nulls at term generation does not stop nulls from reaching functions in the one engine that runs isNull; the rml-fn:isNull of the new FNML text is not implemented in either engine tried, and RMLMapper treats an empty string as not null, unlike the text."}
out['RML-O5']={"effect":"uniform","reason":None,
 "input":inp("Subject map that is a reference giving two values","cases/RML-O5.rml.ttl"),
 "impls":[
 {"tool":"RMLMapper","version":"8.1.0-r380","behaviour":"Generates one subject per value; the same predicate-object triple is repeated for each subject.","output":rd('outputs/RML-O5.rmlmapper.txt',0,3),"cluster":"A"},
 {"tool":"CARML (carml-app-rdf4j jar)","version":"1.5.0 (CARML 1.0.0), Java 25","behaviour":"Same: one subject per value.","output":rd('outputs/RML-O5.carml.txt',0,3),"cluster":"A"}],
 "follows_text":None,"difference":None,
 "summary":"Both engines give a multi-valued subject map several subjects for one iteration (the triples are repeated per subject), which contradicts the sentence that all triples of one iteration share one subject but is what the term-map section says."}
out['RML-O6']={"effect":"constructed","reason":None,
 "input":inp("Template using the same multi-valued reference twice","cases/RML-O6a.rml.ttl"),
 "impls":[
 {"tool":"CARML (carml-app-rdf4j jar)","version":"1.5.0 (CARML 1.0.0), Java 25","behaviour":"Product over the distinct references: both occurrences get the same value, giving 1-1 and 2-2.","output":rd('outputs/RML-O6a.carml.txt',0,3),"cluster":"A"},
 {"tool":"RMLMapper","version":"8.1.0-r380","behaviour":"Treats each occurrence on its own: all four combinations, including 1-2 and 2-1.","output":rd('outputs/RML-O6a.rmlmapper.txt',0,5),"cluster":"B"}],
 "follows_text":None,"difference":"CARML ranges over the set of reference expressions, RMLMapper over every occurrence in the template.",
 "summary":"A template with the same two-valued reference twice yields 2 strings in CARML but 4 in RMLMapper, so the unclear index rule is resolved differently."}
out['RML-O8']={"effect":"constructed","reason":None,
 "input":inp("Object map with an IRI containing a space, with term type rml:UnsafeIRI","cases/RML-O8-UnsafeIRI.rml.ttl"),
 "impls":[
 {"tool":"CARML (carml-app-rdf4j jar)","version":"1.5.0 (CARML 1.0.0), Java 25","behaviour":"Accepts rml:UnsafeIRI and writes the IRI unchanged; rml:UnsafeURI makes the mapping fail to load.","output":'UnsafeIRI: '+pick('outputs/RML-O8-UnsafeIRI.carml.txt','example.com')+'\nUnsafeURI: '+pick('outputs/RML-O8-UnsafeURI.carml.txt','Exception'),"cluster":"A"},
 {"tool":"RMLMapper","version":"8.1.0-r380","behaviour":"Does not know rml:UnsafeIRI or rml:UnsafeURI (nor rml:URI) and makes a blank node instead; plain rml:IRI with a space silently produces no triple.","output":'UnsafeIRI: '+pick('outputs/RML-O8-UnsafeIRI.rmlmapper.txt','example.com')+'\nUnsafeURI: '+pick('outputs/RML-O8-UnsafeURI.rmlmapper.txt','example.com')+'\nIRI: (no triple)',"cluster":"B"}],
 "follows_text":None,"difference":"CARML supports UnsafeIRI (not UnsafeURI), RMLMapper supports neither and falls back to a blank node.",
 "summary":"The unsafe term types left out of the list of allowed term types are handled differently: CARML supports UnsafeIRI but rejects UnsafeURI, RMLMapper turns both into blank nodes."}
out['SSSOM-O13']={"effect":"constructed","reason":None,
 "input":inp("SSSOM/TSV metadata with string values that look like numbers, booleans, null, a date","cases/sssom/in13.sssom.tsv"),
 "impls":[
 {"tool":"sssom-java (sssom-cli)","version":"1.13.2","behaviour":"Writes strings such as 1.1, true, null, 2026-01-01 in plain style, which a YAML reader reads back as a number, boolean, null, date; only a string with a colon gets double quotes. Two-space indentation, slots in schema order.","output":pick('outputs/SSSOM-O13.sssom-java.out.tsv','mapping_set_version','mapping_set_description','2026','comment','"a: b"'),"cluster":"A"},
 {"tool":"sssom-py","version":"0.4.23","behaviour":"Quotes such strings, but with single quotes (not the double quotes the text requires), sorts the slots alphabetically and also lists the built-in prefixes.","output":pick('outputs/SSSOM-O13.sssom-py.out.tsv','mapping_set_version','mapping_set_description','# comment'),"cluster":"B"}],
 "follows_text":"A","difference":"sssom-java uses plain style whenever the syntax allows, so string types are lost; sssom-py keeps them by single-quoting.",
 "summary":"Writing every possible scalar in plain style turns strings like 1.1 and 'no' into numbers and booleans: sssom-java does so (re-reading its output with sssom-py gave 'no' as false and '0x1F' as 31), while sssom-py single-quotes them, which the text does not allow."}
for k,v in out.items(): v['input']['file']=v['input'].get('file')
json.dump(out,open('$DATA/lean-semantic-web-site/defectdata/tests/b12.json','w'),indent=1,ensure_ascii=False)
print(len(out))
