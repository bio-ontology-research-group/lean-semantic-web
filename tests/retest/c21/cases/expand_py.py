import json,sys,pyld
from pyld import jsonld
S='<work>/full/did-core/src/'
m={'https://www.w3.org/ns/did/v1':'did-v1-context.jsonld','https://w3id.org/security/suites/ed25519-2018/v1':'ctx-ed25519-2018.jsonld','https://w3id.org/security/suites/ed25519-2020/v1':'ctx-ed25519-2020.jsonld','https://w3id.org/security/suites/x25519-2019/v1':'ctx-x25519-2019.jsonld','https://w3id.org/security/suites/secp256k1-2019/v1':'ctx-secp256k1-2019.jsonld','https://w3id.org/security/suites/jws-2020/v1':'ctx-jws-2020.jsonld'}
def loader(url,options={}):
    return {'contextUrl':None,'documentUrl':url,'document':json.load(open(S+m[url]))}
jsonld.set_document_loader(loader)
doc=json.load(open(sys.argv[1])); base=sys.argv[2] if len(sys.argv)>2 else None
opts={'base':base} if base else {}
try:
    ex=jsonld.expand(doc,opts)
    print("pyld",pyld.__version__ if hasattr(pyld,'__version__') else '3.3.0',"expand ok; top-level keys:",[list(n) for n in ex]); print(json.dumps(ex))
except Exception as e: print("pyld ERROR",type(e).__name__,str(e)[:300])
