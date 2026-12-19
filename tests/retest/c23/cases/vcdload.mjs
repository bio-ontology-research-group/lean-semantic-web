// loads the real @bedrock/validation schema registry (same logic as its init()) and the real
// @bedrock/vc-delivery workflow schemas; exports compiled validators using the library's own compile()
import {schemas, compile} from '@bedrock/validation';
import fs from 'node:fs'; import path from 'node:path';
const dir=path.resolve('node_modules/@bedrock/validation/schemas');
for(const f of fs.readdirSync(dir).filter(f=>f.endsWith('.js'))){
  const name=path.basename(f,'.js'); const m=await import(path.join(dir,f)); const api=m.default||m;
  if(typeof api==='function'){schemas[name]=api;schemas[name].instance=api();}
  else for(const k in api){schemas[name+'.'+k]=api[k];schemas[name+'.'+k].instance=api[k]();}
}
export const wf=await import('./vcd/schemas/bedrock-vc-workflow.js');
export {compile};
