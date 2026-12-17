import { n3reasoner } from 'eyereasoner'; import fs from 'fs';
for (const f of process.argv.slice(2)) {
  try { const out = await n3reasoner(fs.readFileSync(f,'utf8'), undefined, {output:'deductive_closure'});
    console.log(f.split('/').pop(), 'OK'); console.log(out.split('\n').map(l=>'    '+l).join('\n'));
  } catch (e) { console.log(f.split('/').pop(), 'ERROR', String(e.message||e).replace(/\n/g,' ').slice(0,300)); }
}
