import sys, warnings, logging
logging.disable(logging.CRITICAL)
from rdflib import Literal, XSD
import rdflib
print("rdflib", rdflib.__version__)
probe = {
 "time": ["08:00:00","08:00:00Z","08:00:00+03:00","08:00:00.5","08:00:00.5Z","24:00:00","24:00:00Z","25:00:00","08:00","8:00:00"],
 "date": ["2020-01-31","2020-02-31","2020-031","20200131","2020-W05-5","2020-01","2020","2020-01-31Z","2020-01-31+03:00","-0044-03-15","+2020-01-31"],
 "decimal": ["10.50","-10.50","+10.50","1.05e1",".5","5.","1,000.50","0x10","INF"],
 "double": ["10.50","-10.50","+10.50","1.05e1",".5","5.","1,000.50","0x10","INF"],
}
for dt, vals in probe.items():
    for v in vals:
        lit = Literal(v, datatype=getattr(XSD, dt))
        print(f"xsd:{dt:8s} {v!r:20s} well-formed={'yes' if lit.value is not None else 'NO ':3s} value={lit.value!r}")
