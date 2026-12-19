const jwt=require('./tools/npm/node_modules/jsonwebtoken'); const fs=require('fs');
const tok=fs.readFileSync('cases/o15/token.jwt','utf8'); const pem=fs.readFileSync('cases/o15/pub.pem');
try{const r=jwt.verify(tok,pem,{algorithms:['ES256'],clockTimestamp:1761313700,complete:true});console.log('jsonwebtoken: VERIFIED header',JSON.stringify(r.header));}catch(e){console.log('jsonwebtoken: FAILED',e.message)}
