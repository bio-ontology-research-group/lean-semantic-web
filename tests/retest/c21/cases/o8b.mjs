import {parse} from 'did-resolver'; import {Did} from '@web5/dids';
for (const s of ["did:example:123","DID:example:123","Did:example:123","did:EXAMPLE:123","did:example:ABC"]) {
  console.log("did-resolver parse",JSON.stringify(s),"->",parse(s)?"accepted":"rejected (null)");
  let r; try{r=Did.parse(s)?"accepted":"rejected (null)"}catch(e){r="rejected (throws)"}  console.log("@web5/dids Did.parse",JSON.stringify(s),"->",r);
}
