import abnf, re
from abnf.parser import ABNFGrammarRule
def check(label, text):
    print("###", label); print(text)
    try:
        ABNFGrammarRule("rulelist").parse_all(text.replace("\n","\r\n")+"\r\n")
        print("-> accepted as ABNF")
    except Exception as e:
        print("-> REJECTED:", type(e).__name__, str(e).splitlines()[0][:150])
def undefined(text):
    defs=set(re.findall(r'^([A-Za-z][A-Za-z0-9-]*)\s*=',text,re.M))
    body=re.sub(r'"[^"]*"','',re.sub(r'^[A-Za-z][A-Za-z0-9-]*\s*=','',text,flags=re.M))
    used=set(re.findall(r'[A-Za-z][A-Za-z0-9-]*',body))
    return sorted(used-defs-{'LWSP','IRI'})
b1 = 'dggsLiteral ::= iri-and-whitespace dggs-geomety-data\niri-and-whitespace = "<" IRI ">" LWSP'
b2 = 'dggsLiteral ::= iri-and-space dggs-geometry-data\niri-and-whitespace = "<" IRI ">" LWSP / ""'
check("first ABNF block (Requirement 35) as printed", b1)
check("second ABNF block (Requirement 36) as printed", b2)
for l,t in [("first block, ::= read as =", b1.replace("::=","=")),("second block, ::= read as =", b2.replace("::=","="))]:
    check(l,t); print("   rule names used but not defined (LWSP and IRI come from RFC 5234/3987):", undefined(t))
