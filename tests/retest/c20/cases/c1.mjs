import {parse} from 'did-resolver';
for (const s of ["did:example:123","DID:example:123","did:EXAMPLE:123","Did:example:123"]) { const p=parse(s); console.log(JSON.stringify(s).padEnd(18),"did-resolver parse ->",p?"accepted (method="+p.method+")":"null (rejected)"); }
