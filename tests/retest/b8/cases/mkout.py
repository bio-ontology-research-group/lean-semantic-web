import json,re
O='outputs/'
def L(f,pick=None,start=None,n=8):
    ls=open(O+f).read().split('\n')
    if pick is not None: ls=[ls[i] for i in pick] if isinstance(pick[0],int) else [l for l in ls if any(p in l for p in pick)]
    elif start is not None: ls=ls[start:start+n]
    return '\n'.join(ls[:n])
def tail(f):
    ls=open(O+f).read().split('\n'); i=[k for k,l in enumerate(ls) if l.startswith('== encoder')][0]; return '\n'.join(ls[i:i+5])
def o3():
    ls=open(O+'JSONLD-EXTRAS-O3.jsonld-streaming-parser.txt').read().split('\n'); r=[]
    for h in ('== A ','== B '):
        i=[k for k,l in enumerate(ls) if l.startswith(h) and 'streamingProfile=true' in l][0]; r+=[ls[i],ls[i+2],ls[i+3]]
    i=[k for k,l in enumerate(ls) if l.startswith('== C ') and 'streamingProfile=true' in l][0]; r+=[ls[i],ls[i+2]]
    return '\n'.join(r)
def F(p): return open(p).read()
out={}
# O8
out['NANOPUB-O8']=dict(effect='constructed',reason=None,
 input=dict(label='nanopublication with one extra rdf:type np:Nanopublication quad (in assertion, in pubinfo, or in head)',text=F('cases/O8/type-quad-in-assertion.trig'),file='cases/O8/'),
 impls=[dict(tool='nanopub-java (trustyuri 1.24.1)',version='nanopub 1.107.0',behaviour='Rejects every set with a second nanopublication type quad, wherever it sits, as malformed.',output=L('NANOPUB-O8.nanopub-java.txt'),cluster='A'),
        dict(tool='nanopub-py',version='2.3.0',behaviour='Accepts all of them as valid nanopublications.',output=L('NANOPUB-O8.nanopub-py.txt'),cluster='B')],
 follows_text='A',difference='The Java library enforces "exactly one such quad" over the whole set, the Python library does not check it.',
 summary='Two real nanopublication libraries disagree: the Java one rejects a set containing a second type quad, the Python one accepts it.')
# O13
out['NANOPUB-O13']=dict(effect='uniform',reason=None,
 input=dict(label='four objects with the same label "a": language tagged, xsd:int, plain, explicit xsd:string',text='<s> <p> "a"@en ; "a"^^xsd:int ; "a" ; "a"^^xsd:string  (one graph)',file='cases/TrustyOrder.java, cases/trusty_py.py'),
 impls=[dict(tool='trustyuri-java',version='1.24.1',behaviour='Sorts the language-tagged literal first, then xsd:int, then xsd:string (plain and explicit string merge).',output=L('NANOPUB-O13.trustyuri-java.txt',pick=['@en a','^http']),cluster='A'),
        dict(tool='nanopub-py trusty module',version='2.3.0',behaviour='Same order: language-tagged first, then xsd:int, then xsd:string.',output=L('NANOPUB-O13.nanopub-py.txt',pick=['@en a','^http']),cluster='A')],
 follows_text=None,difference=None,
 summary='Both implementations treat a language-tagged literal as having no datatype and a plain string as xsd:string, so the language-tagged one sorts first; this is one of the readings of rules 7-8, and neither flips to the RDF 1.1 reading.')
# O15
out['NANOPUB-O15']=dict(effect='constructed',reason=None,
 input=dict(label='same label "a" with tags EN, en, de-DE, de-de, Fr, de',text='<s> <p> "a"@EN, "a"@en, "a"@de-DE, "a"@de-de, "a"@Fr, "a"@de  (one graph)',file='cases/TrustyOrder.java, cases/trusty_py.py'),
 impls=[dict(tool='trustyuri-java',version='1.24.1',behaviour='Compares tags after lower-casing: de, de-de, en, fr; the hashed text has the lower-cased tags.',output=L('NANOPUB-O15.trustyuri-java.txt',pick=['@de a','@de-de a','@en a','@fr a']),cluster='A'),
        dict(tool='nanopub-py trusty module',version='2.3.0',behaviour='Compares the raw tags case-sensitively (EN and Fr before de), but writes them lower-cased; so the sequence differs and the hash differs.',output=L('NANOPUB-O15.nanopub-py.txt',pick=['@']),cluster='B')],
 follows_text=None,difference='Java sorts on the lower-cased tag, Python sorts on the raw tag and only lower-cases when writing, giving a different order and therefore a different trusty URI.',
 summary='The two implementations of the trusty URI module put language-tagged literals in a different order when tags differ in case, so they would compute different artifact codes for the same data.')
# O3
out['JSONLD-EXTRAS-O3']=dict(effect='uniform',reason=None,
 input=dict(label='value object with @value before @type; term definition with @id before @type; node with @id before @type',text=F('cases/stream-test.mjs').split('\n')[3]+'\n...',file='cases/stream-test.mjs'),
 impls=[dict(tool='jsonld-streaming-parser',version='5.0.4 (streamingProfile on)',behaviour='Accepts the value object and the term definition although @type comes after other keys; rejects only a node object whose @id comes before @type or whose @context is not first.',output=o3(),cluster='A')],
 follows_text=None,difference=None,
 summary='The only streaming JSON-LD parser (Comunica family) applies the ordering rule to node objects only, so value objects and context definitions are fine, which silently resolves what "JSON node" means.')
# O16
out['JSONLD-EXTRAS-O16']=dict(effect='follows',reason=None,
 input=dict(label='context with "@import" plus own term vs the same merged context without @import',text='{"@context":{"@import":"https://ex.org/base","y":"http://ex/y"}} ; base defines x',file='cases/cbor-test.mjs, cases/cbor_test.py'),
 impls=[dict(tool='@digitalbazaar/cborld (JS)',version='8.1.0',behaviour='Gives "@import" its own term id (102), so the next term y gets 104 instead of 102 in the equivalent context without @import.',output=L('JSONLD-EXTRAS-O16.cborld-js.txt',pick=['== context with @import','== same merged','cbor   : d9cb1d8201a300781a','cbor   : d9cb1d8201a3007568']),cluster='A'),
        dict(tool='cborld (Python port)',version='1.0.0',behaviour='Same: y is encoded as 104 (0x1868) with @import, 102 (0x1866) without.',output=L('JSONLD-EXTRAS-O16.cborld-py.txt',pick=['== context with @import','== same merged','cbor   : d9cb1d8201a300781a','cbor   : d9cb1d8201a3007568']),cluster='A')],
 follows_text='A',difference=None,
 summary='Both CBOR-LD libraries treat the keyword "@import" as an ordinary term and use up a term id for it, as the text literally says, shifting all later ids; the other point (a variable named context vs contextIdentifier) is editorial and shows in no input.')
# O17
out['JSONLD-EXTRAS-O17']=dict(effect='none',reason=None,
 input=dict(label='property-scoped context on p, nested nodes without @context',text='{"@context":"https://ex.org/scoped","plain":{"q":"1"},"p":{"q":"2","p":{"q":"3"}},"q":"4"}',file='cases/cbor-test.mjs, cases/cbor_test.py'),
 impls=[dict(tool='@digitalbazaar/cborld (JS)',version='8.1.0',behaviour='Encodes and decodes the document back to the identical document.',output=L('JSONLD-EXTRAS-O17.cborld-js.txt',pick=['same document']),cluster='A'),
        dict(tool='cborld (Python port)',version='1.0.0',behaviour='Same, identical document after the round trip.',output=L('JSONLD-EXTRAS-O17.cborld-py.txt',pick=['same document']),cluster='A')],
 follows_text=None,difference=None,
 summary='The mismatched parameters and return values in the pseudo-code have no visible effect: both libraries handle property-scoped contexts and nodes without @context and round-trip the document.')
# O18
out['JSONLD-EXTRAS-O18']=dict(effect='none',reason=None,
 input=dict(label='documents with no @context, types and terms without scoped @context',text='{"@type":"T","plain":"1"}  and  {"@context":"https://ex.org/scoped","@type":"T","plain":"1","p":{"q":"2"}}',file='cases/cbor-test.mjs, cases/cbor_test.py'),
 impls=[dict(tool='@digitalbazaar/cborld (JS)',version='8.1.0',behaviour='No error; both documents round-trip unchanged.',output=L('JSONLD-EXTRAS-O18.cborld-js.txt',pick=['same document']),cluster='A'),
        dict(tool='cborld (Python port)',version='1.0.0',behaviour='No error; both documents round-trip unchanged.',output=L('JSONLD-EXTRAS-O18.cborld-py.txt',pick=['same document']),cluster='A')],
 follows_text=None,difference=None,
 summary='Both libraries silently skip a missing @context in input, term definitions and type definitions, so the missing guard in the text is not observable.')
# O21
out['JSONLD-EXTRAS-O21']=dict(effect='follows',reason=None,
 input=dict(label='encode with date table A, decode the same bytes with date table B under the same registry entry id',text='A: 2000-01-02 -> 5, 2001-03-04 -> 6 ; B: 2000-01-02 -> 6, 2001-03-04 -> 5 ; doc {"day":"2000-01-02"}',file='cases/cbor-test.mjs, cases/cbor_test.py'),
 impls=[dict(tool='@digitalbazaar/cborld (JS)',version='8.1.0',behaviour='Decodes without any error to a different date (2001-03-04).',output=tail('JSONLD-EXTRAS-O21.cborld-js.txt'),cluster='A'),
        dict(tool='cborld (Python port)',version='1.0.0',behaviour='Same: silently decodes to the wrong date.',output=tail('JSONLD-EXTRAS-O21.cborld-py.txt'),cluster='A')],
 follows_text='A',difference=None,
 summary='Nothing ties the encoder table to the registry entry, and both libraries just take whatever table they are given, so a mismatch decodes silently to wrong data.')
# NDX-22
rl=open(O+'NDX-22.shapetrees-java.txt').read().split('\n')
out['NDX-22']=dict(effect='uniform',reason=None,
 input=dict(label='recursive plant of a project collection on an existing hierarchy (repository test fixture, mock server)',text='plant(client, context, /data/projects/, ProjectCollectionTree)',file='cases/nd/DumpRootTests.java'),
 impls=[dict(tool='shapetrees-java (janeirodigital)',version='main branch tarball (older algorithm generation)',behaviour='Child assignments point to the root of the planted hierarchy; only the root assignment points to itself, not every assignment.',output='\n'.join([rl[9], rl[10]]) ,cluster='A')],
 follows_text=None,difference=None,
 summary='The only implementation found (an older generation of the algorithm) gives child assignments the planted root as root assignment, not themselves, so it silently does what the vocabulary says and not what the sentence literally says.')
json.dump(out,open('$DATA/lean-semantic-web-site/defectdata/tests/b8.json','w'),indent=1,ensure_ascii=False)
for k,v in out.items():
    print(k,v['effect']); 
    for i in v['impls']: print('   ',i['tool'],'|',i['output'][:230].replace('\n',' // '))
