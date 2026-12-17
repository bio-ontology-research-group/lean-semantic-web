import * as mod from 'websub';
console.log('websub exports:', Object.keys(mod));
const Cls = mod.WebSubSubscriber ?? mod.Subscriber ?? mod.default ?? Object.values(mod).find(v=>typeof v==='function');
const s = new Cls({ callbackURL:'http://localhost:1/cb', secret:'x' });
for (const c of ['A','B','C','D']) {
  try { console.log(c, JSON.stringify(await s._discover('http://127.0.0.1:18795/'+c))); }
  catch(e){ console.log(c,'ERROR',e.message); }
}
