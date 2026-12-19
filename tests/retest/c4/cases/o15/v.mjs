import {jwtVerify,importJWK,decodeProtectedHeader,compactVerify} from './tools/npm/node_modules/jose/dist/webapi/index.js';
import fs from 'fs';
const tok=fs.readFileSync('cases/o15/token.jwt','utf8'); const jwk=JSON.parse(fs.readFileSync('cases/o15/pub.jwk'));
console.log('header',JSON.stringify(decodeProtectedHeader(tok)));
try{const k=await importJWK(jwk,'ES256'); const r=await jwtVerify(tok,k,{currentDate:new Date(1761313700*1000)}); console.log('jose: VERIFIED, header seen',JSON.stringify(r.protectedHeader));}catch(e){console.log('jose: FAILED',e.code,e.message)}
