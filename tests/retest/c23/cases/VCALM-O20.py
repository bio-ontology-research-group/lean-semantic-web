import json,sys,datetime
import dateutil.parser, isodate
from rdflib import Literal, XSD
d=json.load(open(sys.argv[1]))
for k,v in (('expires',d['expires']),('created',d['proof']['created'])):
    print('value',k,v)
    for name,f in (('datetime.fromisoformat',datetime.datetime.fromisoformat),('dateutil.parser.isoparse',dateutil.parser.isoparse),('isodate.parse_datetime',isodate.parse_datetime)):
        try: print(' ',name,'->',f(v))
        except Exception as e: print(' ',name,'-> ERROR',type(e).__name__,e)
    l=Literal(v,datatype=XSD.dateTime); print('  rdflib xsd:dateTime ill_typed =',l.ill_typed,' python value =',l.value)
