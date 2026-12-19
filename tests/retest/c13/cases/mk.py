import json,os,re,shutil
W='.'
B=W+'/cases/o10/'
def rd(n): return open(B+n+'.json').read()
def lenient(t):  # remove trailing commas only
    return re.sub(r',(\s*[\]}])',r'\1',t)
def put(d,obj,files=()):
    p=f'{W}/cases/{d}'; os.makedirs(p,exist_ok=True)
    open(p+'/ro-crate-metadata.json','w').write(obj if isinstance(obj,str) else json.dumps(obj,indent=2))
    for f in files:
        os.makedirs(os.path.dirname(f'{p}/{f}') or p,exist_ok=True); open(f'{p}/{f}','w').write('x\n')
CTX="https://w3id.org/ro/crate/1.2/context"
def desc(): return {"@id":"ro-crate-metadata.json","@type":"CreativeWork","about":{"@id":"./"},"conformsTo":{"@id":"https://w3id.org/ro/crate/1.2"}}
def root(**k):
    r={"@id":"./","@type":"Dataset","name":"Test crate","description":"A minimal crate","datePublished":"2024-01-01","license":{"@id":"https://creativecommons.org/licenses/by/4.0/"}}; r.update(k); return r
LIC={"@id":"https://creativecommons.org/licenses/by/4.0/","@type":"CreativeWork","name":"CC BY 4.0"}
# O11: spec example verbatim
put('o11-web-example', rd('data-entities.03'))
# O12
web=lambda d:{"@id":"https://zenodo.org/record/3541888/files/ro-crate-1.0.0.pdf","@type":"File","name":"RO-Crate specification","contentSize":"310691","encodingFormat":"application/pdf","sdDatePublished":d}
for tag,d in (('spec',"2020-04-09T13:09:21+01:00Z"),('fixed',"2020-04-09T13:09:21+01:00")):
    put('o12-'+tag,{"@context":CTX,"@graph":[desc(),root(hasPart=[{"@id":web(d)["@id"]}]),LIC,web(d)]})
# O13 thumbnail
def thumb(n):
    return [{"@id":"https://omeka.example.org/items/383","@type":["RepositoryObject","ImageObject"],"name":["Photo 1"],
      "hasFile":[{"@id":f"files/{n}/original.jpg"},{"@id":f"files/{n}/thumbnail.jpg"}],"thumbnail":[{"@id":f"files/{n}/thumbnail.jpg"}]}]
for tag,(a,b) in (('spec',(383,384)),('fixed',(384,384))):
    ents=thumb(a)+[{"@id":f"files/{b}/original.jpg","@type":"File"},{"@id":f"files/{b}/thumbnail.jpg","@type":"File"}]
    put('o13-'+tag,{"@context":CTX,"@graph":[desc(),root(hasPart=[{"@id":"https://omeka.example.org/items/383"},{"@id":f"files/{b}/original.jpg"},{"@id":f"files/{b}/thumbnail.jpg"}]),LIC]+ents},files=[f"files/{b}/original.jpg",f"files/{b}/thumbnail.jpg"])
# O14 vocabulary example verbatim
put('o14-spec', rd('crate-focus.02'))
j=json.loads(rd('crate-focus.02'))
for e in j['@graph']:
    if e['@id']=='./': e['mentions']=[{"@id":m} for m in e['mentions']]
put('o14-fixed', j)
# O15 test example wrapped
frag=json.loads('['+lenient(rd('crate-focus.03'))+']')
put('o15-tests',{"@context":CTX,"@graph":[desc()]+frag},files=['sort-and-change-case.ga','test/test1/sort-and-change-case-test.yml'])
# O17: Multiple profiles
put('o17-asprinted','['+rd('profiles.17')+']')
# O18 python example
frag=json.loads('['+rd('workflows.02')+']')
put('o18-python',{"@context":CTX,"@graph":[desc(),root(hasPart=[{"@id":"scripts/analyse_csv.py"}]),LIC]+frag},files=['scripts/analyse_csv.py'])
# O19 complete workflow example verbatim
put('o19-complete', rd('workflows.09'),files=['workflow/alignment.knime'])
# O21 relativizing output
put('o21-permalink', lenient(rd('appendix_relative-uris.16')))
# O22 bagit
bag=[{"@id":"bag1/data/example.txt","name":"Example file"}]
put('o22-bagit',{"@context":CTX,"@graph":[desc(),root(hasPart=[{"@id":"bag1/"},{"@id":"bag1/data/example.txt"}]),LIC,{"@id":"bag1/","@type":"Dataset"}]+bag},files=['bag1/data/example.txt'])
