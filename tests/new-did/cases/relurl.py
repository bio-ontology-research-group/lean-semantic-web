import sys
from urllib.parse import urljoin, urlparse
import rdflib.term, pyld.jsonld as J
base="did:example:123456789abcdefghi"
refs=["#key-1","?service=files","/path","key-1","../x","path/to","//auth/x"]
print("python",sys.version.split()[0])
for r in refs:
    print(repr(r),"urllib.urljoin ->",urljoin(base,r))
print("urlparse(base):",urlparse(base))
for r in refs:
    try: print(repr(r),"pyld prepend_base ->",J.prepend_base(base,r))
    except Exception as e: print(repr(r),"pyld error",e)
