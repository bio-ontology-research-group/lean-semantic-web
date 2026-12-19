import datetime
from rdflib import Literal, XSD
for s in ["2020-04-09T13:09:21+01:00Z","2020-04-09T13:09:21+01:00"]:
    try: r=datetime.datetime.fromisoformat(s)
    except Exception as e: r='ERROR: '+str(e)
    l=Literal(s,datatype=XSD.dateTime)
    print("input",s,"| python datetime.fromisoformat ->",r,"| rdflib xsd:dateTime value ->",l.value)
