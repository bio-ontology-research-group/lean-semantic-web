import sys, prov, prov.model
from prov.model import ProvDocument
print("prov", prov.__version__)
for f in sys.argv[1:]:
    print("##", f)
    d = ProvDocument.deserialize(source=f, format="provn")
    print(d.get_provn())
    print(d.serialize(format="rdf", rdf_format="turtle"))
