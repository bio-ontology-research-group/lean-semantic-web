import {parse} from 'did-resolver';
for (const s of ["did:example:123","did:example:123#keys-1","#key-1"]) {
  const p=parse(s); console.log(JSON.stringify(s),"did-resolver parse ->",p?JSON.stringify({did:p.did,fragment:p.fragment}):"null (not a DID / DID URL)");
}
