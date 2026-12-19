# Count IRI stems per code system in the HL7 terminology package (NamingSystem resources, uniqueId type "iri-stem")
import json,glob,sys
root=sys.argv[1]
tot=0
for f in sorted(glob.glob(root+'/NamingSystem-*.json')):
    d=json.load(open(f))
    stems=[u['value'] for u in d.get('uniqueId',[]) if u.get('type')=='iri-stem']
    uris=[u['value'] for u in d.get('uniqueId',[]) if u.get('type')=='uri']
    if stems:
        tot+=1; print('NamingSystem %-8s systems=%s  iri-stems=%s (count %d)'%(d['name'],uris,stems,len(stems)))
print('NamingSystems in package:',len(glob.glob(root+'/NamingSystem-*.json')),'; with at least one iri-stem:',tot)
