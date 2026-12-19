from urllib.parse import urljoin
import rfc3987
base='http://example.com/crate123/ro-crate-metadata.json'
for rel in ['../crate255/other.txt','../create255/other.txt']:
    print('python urljoin',rel,'=>',urljoin(base,rel),'| rfc3987.resolve =>',rfc3987.resolve(base,rel))
