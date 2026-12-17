# Build a nanopub with nanopub-py, sign it with a throw-away RSA key (nothing is published), print pubinfo subjects.
import warnings; warnings.filterwarnings('ignore')
import sys, importlib.metadata as m
from base64 import b64encode
from Crypto.PublicKey import RSA
from rdflib import Graph, URIRef, Literal, Namespace, RDF
from nanopub import Nanopub, NanopubConf
from nanopub.profile import Profile
key = RSA.generate(2048)
priv = b64encode(key.export_key(format='DER', pkcs=8)).decode(); pub = b64encode(key.publickey().export_key(format='DER')).decode()
prof = Profile(agent_id='https://example.org/agent/1', name='Test', private_key=priv, public_key=pub)
EX = Namespace('http://example.org/')
a = Graph(); a.add((EX.mosquito, EX.transmits, EX.malaria))
p = Graph(); p.add((URIRef('http://purl.org/nanopub/temp/np/assertion'), URIRef('http://www.w3.org/ns/prov#wasDerivedFrom'), EX.paper))
i = Graph()
np_ = Nanopub(conf=NanopubConf(profile=prof, add_prov_generated_time=False, add_pubinfo_generated_time=False, attribute_assertion_to_profile=False, attribute_publication_to_profile=True), assertion=a, provenance=p, pubinfo=i)
np_.sign()
print('nanopub-py', m.version('nanopub'))
print('is_valid:', np_.is_valid)
subs = {}
for s_, p_, o_ in np_.pubinfo:
    subs.setdefault(str(s_), []).append(str(p_).split('/')[-1])
for s_, ps in subs.items(): print('pubinfo subject', s_, '->', ps)
print('nanopub URI:', np_.source_uri)
