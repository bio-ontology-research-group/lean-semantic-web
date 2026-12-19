const fs=require('fs'),path=require('path'),JSON5=require('json5');
for(const f of fs.readdirSync(process.argv[2]).sort()){const t=fs.readFileSync(path.join(process.argv[2],f),'utf8');let a,b;
try{JSON.parse(t);a='ok'}catch(e){a='ERR '+e.message.slice(0,50)}
try{JSON5.parse(t);b='ok'}catch(e){b='ERR'}
console.log(f,'JSON.parse:',a,'json5:',b)}
