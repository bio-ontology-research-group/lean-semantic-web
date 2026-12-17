import json, os, re
W='$DATA/semweb-audit-scratch/retest/b14'
OUT='$DATA/lean-semantic-web-site/defectdata/tests/b14.json'
def lines(f):
    return [l.rstrip('\n') for l in open(os.path.join(W,'outputs',f), encoding='utf8')]
def pick(f, *subs, after=None):
    """lines of outputs/f in file order that contain any of subs (verbatim, stripped); each sub must match."""
    L = lines(f); res=[]
    start = 0
    if after:
        start = next(i for i,l in enumerate(L) if after in l)
    for s in subs:
        i = next((i for i in range(start,len(L)) if s in L[i]), None)
        assert i is not None, (f, s)
        res.append(L[i].strip()[:230]); 
    return '\n'.join(res)
def case(f): return open(os.path.join(W,'cases',f),encoding='utf8').read().strip()
def impl(tool,version,behaviour,output,cluster): return {"tool":tool,"version":version,"behaviour":behaviour,"output":output,"cluster":cluster}
R={}
def put(id, effect, inp, impls, follows, diff, summary, reason=None):
    R[id]={"effect":effect,"reason":reason,"input":inp,"impls":impls,"follows_text":follows,"difference":diff,"summary":summary}
    json.dump(R, open(OUT,'w'), indent=1, ensure_ascii=False)

# HDT-O14
put("HDT-O14","uniform",
 {"label":"six triples in scrambled order; HDT files with the predicate list or object list of a subject stored unsorted","text":case("HDT-O14.nt"),"file":"cases/HDT-O14.nt"},
 [impl("hdt-java","3.0.10","Wrote the lists sorted ascending. On a hand-edited file with an unsorted object list, asking for a triple that exists returned nothing (the binary search skipped it); with an unsorted predicate list the same happened.",
       pick("HDT-O14.hdt-java.txt",">> Query: |http://e/s1| |http://e/p1| |http://e/o1|","Iterated 0 triples", after="=== o14_uO"),"A"),
  impl("hdt-rs (Rust crate hdt)","0.8.0","Wrote the lists sorted ascending from the same unsorted input (predicates 1,2,3 and objects 1,2,1,3,1,3). On a hand-edited unsorted predicate list it answered the full scan correctly but returned no result for the existing triple s1 p3 o3.",
       pick("HDT-O14.hdt-rs-written.txt","Sp [1, 2, 3, 2]","So [1, 2, 1, 3, 1, 3]")+"\n"+pick("HDT-O14.hdt-rs.txt",">> Query: http://e/s1 http://e/p3 http://e/o3","Iterated 0 triples",after="=== o14_uP"),"A")],
 None,"Both libraries sort the lists on writing and rely on that order on reading; an unsorted list makes lookups of existing triples fail.",
 "Section 3.4.2 never says the lists are sorted, yet both implementations write them sorted and their binary search silently returns wrong answers if a file has them unsorted.")
# HDT-O6
put("HDT-O6","uniform",
 {"label":"graphs with n subjects, n predicates, n objects for n = 3, 4, 7, 8","text":case("HDT-O6.n4.nt"),"file":"cases/HDT-O6.n4.nt"},
 [impl("hdt-java","3.0.10","Uses as many bits per ID as the largest ID needs: 2 bits for n=3, 3 bits for n=4, 3 for n=7, 4 for n=8, so n=4 is not squeezed into log2(4)=2 bits.",
       pick("HDT-O6.hdt-java.txt","== n=4","Sp [1, 2, 3, 4] bits 3",after="== n=4"),"A"),
  impl("hdt-rs (Rust crate hdt)","0.8.0","Same widths: 2, 3, 3 and 4 bits for n=3, 4, 7, 8.",
       pick("HDT-O6.hdt-rs.txt","== n=8","Sp [1, 2, 3, 4, 5, 6, 7, 8] bits 4",after="== n=8"),"A")],
 None,"Both write ceil(log2(n+1)) bits, enough to hold the ID n itself.",
 "Both libraries use enough bits to store the largest ID (3 bits for n=4), so the loose wording 'log(n) bits' is read as 'bits needed for n' and not literally as log2(n).")
# HDT-O9
put("HDT-O9","uniform",
 {"label":"the first control information of an HDT file written by each library, and a file given the control information as the text describes it","text":"$HDT 0x0f format:<http://purl.org/HDT/hdt#HDTv1>;$END   (cookie, one byte of version/component/presence bits, text options, $END)","file":None},
 [impl("hdt-java","3.0.10","Writes the cookie, a whole type byte, the format IRI ended by a zero byte, then properties as key=value; text ended by a zero byte and a checksum; no bit fields. Rejected a file with the control information built as the text describes.",
       pick("HDT-O9.control-info-bytes.txt","hdt-java")+"\n"+pick("HDT-O9.spec-literal.txt","IllegalFormatException"),"A"),
  impl("hdt-rs (Rust crate hdt)","0.8.0","Writes the same layout (the options are the text Software=hdt_rs;). Rejected the file with the described control information.",
       pick("HDT-O9.control-info-bytes.txt","hdt-rs")+"\n"+pick("HDT-O9.spec-literal.txt","InvalidControlType"),"A")],
 None,"Both use the same byte-oriented layout with NUL-terminated strings, key=value options and a checksum, which is not the bit layout the text sketches.",
 "Real HDT files use a byte-level control information with NUL-terminated strings that the text does not describe, and both libraries reject control information written as the text reads.")
# N3-O14
put("N3-O14","uniform",
 {"label":"two rules, each firing only while the other's conclusion is absent from the reasoning scope (second file: same rules in the opposite order)","text":case("N3-O14.r1r2.n3"),"file":"cases/N3-O14.r1r2.n3"},
 [impl("EYE (eyereasoner)","21.1.28","Fired whichever rule was written first and blocked the other; swapping the rule order gave :b a :F instead of :a a :F. A rule whose notIncludes target is derived later by another rule was not fired in either order.",
       pick("N3-O14.eye.txt",":a a :F.",":b a :F.",":c a :G.") ,"A"),
  impl("Eyeling","2.35.31","Same: first rule in the file won (:a a :F), swapped order gave :b a :F; the late-derived target also blocked the rule in either order.",
       pick("N3-O14.eyeling.txt",":a a :F .",":b a :F ."),"A")],
 None,None,
 "Where the reasoning scope is circular (two rules each depending on the other's absence) the result depends on the order of the rules in the file in both reasoners, so the 'closure except this rule' wording gives no unique answer.")
# N3-O5
put("N3-O5","uniform",
 {"label":"blank node property list whose first predicate is a prefixed name starting with 'id'","text":case("N3-O5.a.n3"),"file":"cases/N3-O5.a.n3"},
 [impl("N3.js","2.13.12","Read [ id:x :o ] as an ordinary property list with predicate id:x.",pick("N3-O5.n3js.txt","N3-O5.a.n3 OK 2","_:n3-0 <http://e/id#x> <http://e/o>"),"A"),
  impl("EYE (eyereasoner)","21.1.28","Same: blank node with predicate id:x.",pick("N3-O5.eye.txt","N3-O5.a.n3 OK","_:e_2 id:x :o."),"A"),
  impl("rdflib N3 parser","7.6.0","Same: blank node with predicate http://e/id#x.",pick("N3-O5.rdflib.txt","N3-O5.a.n3 OK 2","http://e/id#x"),"A"),
  impl("Eyeling","2.35.31","Same: a rule sees predicate id:x. (It is the only one that also understands the real IRI property list [ id <iri> ; ... ], where the other three give a syntax error.)",pick("N3-O5.eyeling.txt","N3-O5.a.n3 plus rule",":r :found id:x ."),"A")],
 None,None,
 "All four N3 parsers read [ id:x :o ] as a normal property list, so none of them applies the longest-match tokenisation that would make it an IRI property list.")
# WEB-RFCS-O12
put("WEB-RFCS-O12","constructed",
 {"label":"Link headers with rel written as Next, NEXT or next, then looked up as next","text":case("WEB-RFCS-O12.txt"),"file":"cases/WEB-RFCS-O12.txt"},
 [impl("http-link-header (npm)","2.0.0","Keeps the value as written (Next) but its rel('next') lookup compares case-insensitively and finds the link.",pick("WEB-RFCS-O12.js.txt","http-link-header rel('next'): [{\"uri\":\"https://example.org/n\",\"rel\":\"Next\"}]",after="CASE upper"),"A"),
  impl("requests","2.34.2","Keeps Next as the key of links, so a lookup of next finds nothing.",pick("WEB-RFCS-O12.python.txt","requests Response.links: {'Next'",after="CASE upper"),"B"),
  impl("httpx","0.29.0","Same as requests: key Next.",pick("WEB-RFCS-O12.python.txt","httpx Response.links: {'Next'",after="CASE upper"),"B"),
  impl("linkheader (PyPI, module link_header)","0.4.3","Keeps Next; a lookup for next finds nothing.",pick("WEB-RFCS-O12.python.txt","links_by_attr_pairs([('rel','next')]): []",after="CASE upper"),"B"),
  impl("link_header (Ruby gem)","0.0.8","Keeps Next; find_link for next returns nil.",pick("WEB-RFCS-O12.ruby.txt","find_link(['rel','next']): nil",after="CASE upper"),"B"),
  impl("parse-link-header (npm)","2.0.0","Keeps Next as the key.",pick("WEB-RFCS-O12.js.txt","parse-link-header: {\"Next\"",after="CASE upper"),"B")],
 None,"One library matches the relation type case-insensitively, the other five keep and match the exact case, so rel=\"Next\" is not found when asking for next.",
 "None of the six libraries lower-cases the relation type as the algorithm in the appendix does; only one still finds it case-insensitively, the rest lose the link when looking up next.")
# WEB-RFCS-O9
put("WEB-RFCS-O9","constructed",
 {"label":"a Link header value with two anchor parameters","text":case("WEB-RFCS-O9.txt").split("\n")[1].split("\t",1)[1],"file":"cases/WEB-RFCS-O9.txt"},
 [impl("requests","2.34.2","Keeps only the last anchor (a2); the first is silently dropped.",pick("WEB-RFCS-O9.python.txt","requests parse_header_links: [{'url': 'https://example.org/n', 'rel': 'related', 'anchor': 'https://example.org/a2'}]",after="CASE two"),"A"),
  impl("httpx","0.29.0","Same: last anchor only.",pick("WEB-RFCS-O9.python.txt","httpx Response.links: {'related': {'url': 'https://example.org/n', 'rel': 'related', 'anchor': 'https://example.org/a2'}}",after="CASE two"),"A"),
  impl("parse-link-header (npm)","2.0.0","Keeps only the last anchor.",pick("WEB-RFCS-O9.js.txt","parse-link-header: {\"related\":{\"rel\":\"related\",\"anchor\":\"https://example.org/a2\"",after="CASE two"),"A"),
  impl("http-link-header (npm)","2.0.0","Keeps both anchors as a list.",pick("WEB-RFCS-O9.js.txt","http-link-header refs",after="CASE two"),"B"),
  impl("linkheader (PyPI)","0.4.3","Keeps both anchor pairs in order.",pick("WEB-RFCS-O9.python.txt","LinkHeader.parse",after="CASE two"),"B"),
  impl("link_header (Ruby gem)","0.0.8","Keeps both anchor pairs in order.",pick("WEB-RFCS-O9.ruby.txt","link_header links",after="CASE two"),"B")],
 None,"Three libraries keep only the last anchor value, three keep all of them.",
 "With two anchor parameters, half the libraries silently keep just the last one and half keep both, so the same header gives different link contexts.")
# VC-O12
put("VC-DATA-INTEGRITY-O12","uniform",
 {"label":"multibase strings for the byte strings 00 00 ab, 00 ab, ab (all the integer 171)","text":case("VC-DATA-INTEGRITY-O12.txt"),"file":"cases/VC-DATA-INTEGRITY-O12.txt"},
 [impl("multiformats (npm) and the decoder printed in the CID spec","14.0.8","Decode to the byte strings with their leading zero bytes (3, 2 and 1 bytes), not to the integer 171.",pick("VC-DATA-INTEGRITY-O12.js.txt","base16 f0000ab","base16 f00ab","base16 fab"),"A"),
  impl("py-multibase","2.1.0","Same: 3, 2 and 1 bytes.",pick("VC-DATA-INTEGRITY-O12.python.txt","f0000ab","f00ab","fab"),"A"),
  impl("multibase (Rust crate)","0.9.3","Same: 3, 2 and 1 bytes.",pick("VC-DATA-INTEGRITY-O12.rust.txt","f0000ab","f00ab","fab"),"A")],
 None,None,
 "All libraries decode a multibase string to bytes and keep leading zero bytes, so three different strings stay distinct although they would all map to the integer 171.")
# VC-O13
put("VC-DATA-INTEGRITY-O13","constructed",
 {"label":"controlled identifier document whose service map has type and serviceEndpoint but no id","text":case("VC-DATA-INTEGRITY-O13.json"),"file":"cases/VC-DATA-INTEGRITY-O13.json"},
 [impl("pydid (Python DID document model)","0.5.3","Rejected the document: the service id is required.",pick("VC-DATA-INTEGRITY-O13.pydid.txt","VC-DATA-INTEGRITY-O13.json pydid REJECTED"),"A"),
  impl("go-did (Go)","v0.22.4","Accepted the document; the service has an empty id.",pick("VC-DATA-INTEGRITY-O13.go-did.txt","VC-DATA-INTEGRITY-O13.json go-did ACCEPTED","service id="),"B")],
 None,"One library requires the service id (as the MUST sentence says), the other treats it as optional (as the OPTIONAL sentence says).",
 "A service without id is rejected by one DID document library and accepted by another, matching the two contradictory sentences.")
