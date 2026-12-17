import sys, json
from cborld import encode, decode
XD='http://www.w3.org/2001/XMLSchema#date'
ctxs = {
 'https://ex.org/base': {'@context': {'@vocab':'http://ex/','x':'http://ex/x'}},
 'https://ex.org/with-import': {'@context': {'@import':'https://ex.org/base','y':'http://ex/y'}},
 'https://ex.org/merged': {'@context': {'@vocab':'http://ex/','x':'http://ex/x','y':'http://ex/y'}},
 'https://ex.org/dates': {'@context': {'@vocab':'http://ex/','day':{'@id':'http://ex/day','@type':XD}}},
 'https://ex.org/scoped': {'@context': {'@version':1.1,'@vocab':'http://ex/','T':{'@id':'http://ex/T'},'p':{'@id':'http://ex/p','@context':{'q':'http://ex/q-from-p'}},'plain':{'@id':'http://ex/plain'},'q':'http://ex/q-global'}},
}
def dl(url):
    if url in ctxs: return {'contextUrl':None,'documentUrl':url,'document':ctxs[url]}
    raise Exception('no '+url)
def rt(name, doc, table=None, table_dec=None):
    print('== '+name); print('input  : '+json.dumps(doc, separators=(',',':')))
    try:
        enc_loader=(lambda registry_entry_id: table)
        dec_loader=(lambda registry_entry_id: table_dec or table)
        b = encode(jsonld_document=doc, document_loader=dl, registry_entry_id=2 if table else 1, type_table_loader=enc_loader)
        print('cbor   : '+b.hex())
        out = decode(cborld_bytes=b, document_loader=dl, type_table_loader=dec_loader)
        print('decoded: '+json.dumps(out, separators=(',',':')))
        print('same document (ignoring key order): '+str(out==doc))
    except Exception as e: print('ERROR  : %s %s'%(type(e).__name__, e))
w=sys.argv[1]
if w=='O16':
    rt('context with @import (term x from import, y own)', {'@context':'https://ex.org/with-import','x':'a','y':'b'})
    rt('same merged context written out without @import', {'@context':'https://ex.org/merged','x':'a','y':'b'})
    rt('embedded context with @import', {'@context':{'@import':'https://ex.org/base','y':'http://ex/y'},'x':'a','y':'b'})
    rt('embedded context, same terms, no @import', {'@context':{'@vocab':'http://ex/','x':'http://ex/x','y':'http://ex/y'},'x':'a','y':'b'})
if w=='O17':
    rt('property-scoped context on p; sibling without @context; nested node without @context', {'@context':'https://ex.org/scoped','plain':{'q':'1'},'p':{'q':'2','p':{'q':'3'}},'q':'4'})
if w=='O18':
    rt('no @context anywhere (input, term defs, types)', {'@type':'T','plain':'1'})
    rt('context with only plain term definitions, typed node, property without @context in def', {'@context':'https://ex.org/scoped','@type':'T','plain':'1','p':{'q':'2'}})
if w=='O21':
    A={XD:{'2000-01-02':5,'2001-03-04':6}}; B={XD:{'2000-01-02':6,'2001-03-04':5}}
    rt('same table on both sides', {'@context':'https://ex.org/dates','day':'2000-01-02'}, A)
    rt('encoder table A, decoder table B (same registry entry id 2)', {'@context':'https://ex.org/dates','day':'2000-01-02'}, A, B)
