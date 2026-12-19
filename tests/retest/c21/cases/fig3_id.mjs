import {parse} from 'did-resolver';
for (const s of ["did:example:123","example:123","DID:example:123","did:Example:123"]) console.log(JSON.stringify(s),"did-resolver parse ->",JSON.stringify(parse(s)));
