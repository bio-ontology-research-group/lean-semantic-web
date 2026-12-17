import json,rdflib,re
blocks=json.load(open('dcat3_examples.json'))
pre="""@prefix dcat: <http://www.w3.org/ns/dcat#> . @prefix dcterms: <http://purl.org/dc/terms/> . @prefix dct: <http://purl.org/dc/terms/> . @prefix foaf: <http://xmlns.com/foaf/0.1/> .
@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> . @prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> . @prefix owl: <http://www.w3.org/2002/07/owl#> . @prefix xsd: <http://www.w3.org/2001/XMLSchema#> .
@prefix skos: <http://www.w3.org/2004/02/skos/core#> . @prefix vcard: <http://www.w3.org/2006/vcard/ns#> . @prefix prov: <http://www.w3.org/ns/prov#> . @prefix time: <http://www.w3.org/2006/time#> .
@prefix spdx: <http://spdx.org/rdf/terms#> . @prefix geosparql: <http://www.opengis.net/ont/geosparql#> . @prefix gsp: <http://www.opengis.net/ont/geosparql#> . @prefix adms: <http://www.w3.org/ns/adms#> . @prefix locn: <http://www.w3.org/ns/locn#> .
@prefix odrl: <http://www.w3.org/ns/odrl/2/> . @prefix ex: <http://example.org/> . @prefix sdo: <http://schema.org/> . @prefix schema: <http://schema.org/> . @prefix xhv: <http://www.w3.org/1999/xhtml/vocab#> . @prefix pav: <http://purl.org/pav/> . @prefix qb: <http://purl.org/linked-data/cube#> . @prefix org: <http://www.w3.org/ns/org#> . @prefix void: <http://rdfs.org/ns/void#> . @prefix dqv: <http://www.w3.org/ns/dqv#> . @prefix oa: <http://www.w3.org/ns/oa#> . @prefix cnt: <http://www.w3.org/2011/content#> . @prefix ga-courts: <http://example.org/ga-courts/> . @prefix : <http://example.org/> .
"""
ok=[]
for i,b in enumerate(blocks):
    try:
        g=rdflib.Graph(); g.parse(data=pre+b,format='turtle')
        open(f'dcatex/ex{i:02d}.ttl','w').write(pre+b); ok.append(i)
    except Exception as e: pass
print(len(ok),'of',len(blocks),'parse:',ok)
