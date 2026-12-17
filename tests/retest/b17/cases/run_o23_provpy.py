import sys, prov
from prov.model import ProvDocument
print("prov", prov.__version__)
for f in sys.argv[1:]:
    print("##", f)
    try:
        d = ProvDocument.deserialize(source=f, format="provn")
        print(d.get_provn())
    except Exception as e:
        print("ERROR", type(e).__name__, str(e)[:300])
