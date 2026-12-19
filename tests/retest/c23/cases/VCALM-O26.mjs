import {H} from './common.mjs';
for(const name of ['x','/x','','/','x/y','/a/b','/a/0']){
  const variables={}; try{ H.setVariable({variables,name,value:'V'}); console.log(JSON.stringify(name),'=> variables =',JSON.stringify(variables)); }
  catch(e){ console.log(JSON.stringify(name),'=> ERROR',e.name,e.message); }
}
