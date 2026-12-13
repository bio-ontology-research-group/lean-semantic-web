from pyld import jsonld
import pyld
base="did:example:123456789abcdefghi"
refs=["#key-1","?service=files","/path","key-1","../x","path/to","//auth/x"]
doc={"@context":{"auth":{"@id":"https://example.org/v#auth","@type":"@id","@container":"@set"}},"@id":base,"auth":refs}
ex=jsonld.expand(doc,{"base":base})
print("pyld",pyld.__version__ if hasattr(pyld,'__version__') else '', [x["@id"] for x in ex[0]["https://example.org/v#auth"]])
