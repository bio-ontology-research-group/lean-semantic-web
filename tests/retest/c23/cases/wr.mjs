import {classifyRequest,queriesOf,credentialQueriesOf,didAuthMethodSupported} from '@interop/wallet-request';
import {readFileSync} from 'fs';
const [mode,...files]=process.argv.slice(2);
for(const f of files){
  const d=JSON.parse(readFileSync(f)); const name=f.split('/').pop(); console.log('==',name);
  const qs=queriesOf(d); console.log('queriesOf: kept',qs.length,'of',[].concat(d.query).length,'queries');
  try{ const p=classifyRequest(d); console.log('classifyRequest -> didAuth =',p.didAuth,', credential queries =',p.vcQueries.length);}catch(e){console.log('classifyRequest -> THROWS:',e.message);}
  if(mode==='methods'){ for(const pm of [['key'],['web'],['key','web']]) console.log('didAuthMethodSupported with wallet DID methods',JSON.stringify(pm),'->',didAuthMethodSupported(qs,pm)); }
  if(mode==='cq'){ for(const q of qs.filter(q=>q.type==='QueryByExample')) console.log('credentialQueriesOf -> array of',credentialQueriesOf(q).length,'detail object(s)'); }
}
