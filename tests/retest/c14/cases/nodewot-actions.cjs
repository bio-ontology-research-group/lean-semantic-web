const fs=require('fs'); const {parseTD}=require('@node-wot/td-tools');
for (const f of process.argv.slice(2)) { const t=parseTD(fs.readFileSync(f,'utf8'));
 console.log(f.split('/').pop()+' node-wot td-tools 0.9.0: actions='+JSON.stringify(Object.keys(t.actions||{}))+' ; unknown member "action"='+(t.action?JSON.stringify(Object.keys(t.action)):'absent')); }
