const fs=require('fs'); const R=fs.readFileSync(process.argv[2],'utf8').trimEnd();
console.log('Node', process.version, 'RegExp; regex =', R);
const re=new RegExp('^(?:'+R+')$');
for (const v of fs.readFileSync(process.argv[3],'utf8').split('\n')) if(v) console.log('  '+v.padEnd(8)+' full match: '+re.test(v));
