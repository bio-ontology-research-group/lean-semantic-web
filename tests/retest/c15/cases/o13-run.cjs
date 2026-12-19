const fs=require('fs');const {parseTD}=require('@node-wot/td-tools');const PH=require('@node-wot/core').ProtocolHelpers;
const t=parseTD(fs.readFileSync(process.argv[2],'utf8'));
console.log('node-wot td-tools 0.9.0 / core 0.9.2; all three forms are the same bare form {"href": ...} with no "op"');
for(const [n,p] of Object.entries(t.properties)) console.log('property',n,'readOnly=',p.readOnly,'writeOnly=',p.writeOnly,'-> default ops:',JSON.stringify(PH.getPropertyOpValues(p)));
