import {readFileSync} from 'fs'; import {calculateJwkThumbprint} from 'jose';
const doc=JSON.parse(readFileSync('../cases/CID-example13.json'));
const vm=doc.authentication[1], jwk=vm.publicKeyJwk;
const tp=await calculateJwkThumbprint({kty:jwk.kty,crv:jwk.crv,x:jwk.x},'sha256');
console.log("method id:",vm.id); console.log("kid in example:",jwk.kid);
console.log("jose RFC 7638 SHA-256 thumbprint of the key:",tp);
console.log("kid equals thumbprint:",jwk.kid===tp);
console.log("id contains kid:",vm.id.includes(jwk.kid));
