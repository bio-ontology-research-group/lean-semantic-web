import {findVerificationMethod} from '@digitalbazaar/did-io';
import {readFileSync} from 'fs';
for (const f of ["CIDO11.json","CIDO11b.json"]) {
  const doc=JSON.parse(readFileSync('../cases/'+f));
  console.log("==",f,"authentication=",JSON.stringify(doc.authentication),"VM id=",doc.verificationMethod[0].id);
  for (const q of [{methodId:"#key-1"},{methodId:"did:example:123#key-1"},{purpose:"authentication"}]) {
    const r=findVerificationMethod({doc,...q}); console.log("did-io findVerificationMethod",JSON.stringify(q),"->",r?("found id="+r.id):"undefined");
  }
}
