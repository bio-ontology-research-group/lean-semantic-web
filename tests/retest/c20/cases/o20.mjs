import {readFileSync} from 'fs'; import {findVerificationMethod} from '@digitalbazaar/did-io';
const doc=JSON.parse(readFileSync('../cases/CID-example29-repaired.json'));
for (const [rel,ref] of [["authentication",doc.authentication[0]],["assertionMethod",doc.assertionMethod[0]],["assertionMethod",doc.assertionMethod[1]]]) {
  const m=findVerificationMethod({doc,methodId:ref});
  console.log("did-io (comma repaired) look up",ref,"("+rel+") ->",m?"found":"undefined, no verification method with that id in the document");
}
console.log("did-io look up the real method id https://multikey.example/issuer/123#key-1 ->",findVerificationMethod({doc,methodId:"https://multikey.example/issuer/123#key-1"})?"found":"undefined");
