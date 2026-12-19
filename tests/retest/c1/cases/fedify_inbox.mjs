import { createFederation, MemoryKvStore } from '@fedify/fedify';
import { Create, Update, Like, Follow, Note, Person } from '@fedify/vocab';
const federation = createFederation({ kv: new MemoryKvStore(), skipSignatureVerification: true });
const got = [];
federation
  .setActorDispatcher('/users/{identifier}', async (ctx, id) => id === 'alice' ? new Person({ id: ctx.getActorUri(id), preferredUsername: id, inbox: ctx.getInboxUri(id) }) : null)
  .setKeyPairsDispatcher(async () => []);
federation.setInboxListeners('/users/{identifier}/inbox', '/inbox')
  .on(Create, async (ctx, a) => { got.push('Create ' + a.id); })
  .on(Update, async (ctx, a) => { got.push('Update ' + (a.id ?? '(no id)')); })
  .on(Like, async (ctx, a) => { got.push('Like ' + a.id); });
const AS = 'https://www.w3.org/ns/activitystreams';
const post = async (label, path, body, ctype = 'application/activity+json') => {
  const r = await federation.fetch(new Request('https://example.com' + path, { method: 'POST', headers: { 'Content-Type': ctype }, body: typeof body === 'string' ? body : JSON.stringify(body) }), { contextData: undefined });
  console.log(`${label} -> HTTP ${r.status}`);
};
const create = (id) => ({ '@context': AS, id: 'https://remote.example/s/' + id, type: 'Create', actor: 'https://remote.example/u/bob', to: ['https://example.com/users/alice'], object: { id: 'https://remote.example/o/' + id, type: 'Note', attributedTo: 'https://remote.example/u/bob', content: 'x' } });
await post('valid Create to /users/alice/inbox', '/users/alice/inbox', create('1'));
await post('same activity delivered again', '/users/alice/inbox', create('1'));
await post('body that is not an activity', '/users/alice/inbox', { foo: 'bar' });
await post('valid activity, Content-Type text/plain', '/users/alice/inbox', create('2'), 'text/plain');
await post('recipient does not exist (/users/nobody/inbox)', '/users/nobody/inbox', create('3'));
await post('valid Create to the shared inbox /inbox', '/inbox', create('4'));
console.log('activities handed to the application:', JSON.stringify(got));
// O13: Update
await post('Update of object whose id is on ANOTHER origin than the actor (https://victim.example/o/1)', '/users/alice/inbox', { '@context': AS, id: 'https://remote.example/s/u1', type: 'Update', actor: 'https://remote.example/u/bob', to: ['https://example.com/users/alice'], object: { id: 'https://victim.example/o/1', type: 'Note', attributedTo: 'https://remote.example/u/bob', content: 'forged' } });
await post('Transient Update with no id', '/users/alice/inbox', { '@context': AS, type: 'Update', actor: 'https://remote.example/u/bob', to: ['https://example.com/users/alice'], object: { id: 'https://remote.example/o/1', type: 'Note', attributedTo: 'https://remote.example/u/bob', content: 'v2' } });
console.log('activities handed to the application:', JSON.stringify(got));
process.exit(0);
