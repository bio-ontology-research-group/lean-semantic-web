const start = require('./ap_server.cjs');
const AS = 'https://www.w3.org/ns/activitystreams';
const PUB = AS + '#Public';
const ct = { 'Content-Type': 'application/ld+json; profile="https://www.w3.org/ns/activitystreams"' };
const acc = { Accept: 'application/activity+json' };
const B = 'http://127.0.0.1:18951';
const J = (o) => JSON.stringify(o);
(async () => {
  const { stop, apex } = await start(18951);
  // observe what the server would deliver / forward (queueForDelivery is the library's own hand-over to its delivery queue)
  const delivered = [];
  const origQ = apex.queueForDelivery.bind(apex);
  apex.queueForDelivery = async (actor, act, addrs) => { delivered.push({ type: act.type, addrs }); return origQ(actor, act, addrs).catch(() => {}); };
  const post = async (path, body, headers = ct) => { const r = await fetch(B + path, { method: 'POST', headers, body: J(body) }); return { status: r.status, location: r.headers.get('location'), text: await r.text() }; };
  const get = async (path) => { const r = await fetch(B + path, { headers: acc }); const t = await r.text(); try { return { status: r.status, body: JSON.parse(t) }; } catch { return { status: r.status, body: t.slice(0, 100) }; } };
  const outbox = async (a) => (await get(`/outbox/${a}?page=true`)).body.orderedItems || [];
  const show = (o) => console.log(J(o));

  console.log('==== ACTIVITY-PUB-O4: client submits ids of its own choosing ====');
  let r = await post('/outbox/alice', { '@context': AS, id: 'https://evil.example/forged-activity-1', type: 'Create', actor: 'https://localhost/u/alice',
    to: [PUB], object: { id: 'https://evil.example/forged-note-1', type: 'Note', content: 'hi', attachment: { id: 'https://evil.example/forged-nested-1', type: 'Document', name: 'n' } } });
  console.log('POST Create with id=https://evil.example/forged-activity-1, embedded Note id=https://evil.example/forged-note-1, nested attachment id=https://evil.example/forged-nested-1');
  console.log(' ->', r.status, 'Location:', r.location);
  let items = await outbox('alice'); let c = items[0];
  console.log(' stored Create id:', c.id); console.log(' stored object id:', J((c.object||{}).id || c.object));
  console.log(' stored nested attachment id:', J(((c.object||{}).attachment||{}).id));
  r = await post('/outbox/alice', { '@context': AS, id: 'https://evil.example/forged-like-1', type: 'Like', actor: 'https://localhost/u/alice', to: [PUB], object: c.id });
  items = await outbox('alice'); console.log(' Like submitted with id=https://evil.example/forged-like-1 -> status', r.status, 'stored id:', items[0].id);

  console.log('\n==== ACTIVITY-PUB-O7 / O10: Example 15 note wrapped into a Create (what ids and published does the server give?) ====');
  r = await post('/outbox/alice', { '@context': AS, type: 'Note', content: 'This is a note', published: '2015-02-10T15:04:55Z', to: ['https://example.org/~john/'], cc: ['https://example.com/~erik/followers', PUB] });
  items = await outbox('alice'); c = items[0];
  console.log(' POST ->', r.status, 'Location:', r.location);
  console.log(' Create id        :', c.id); console.log(' object id        :', c.object.id);
  console.log(' actor            :', J(c.actor));
  console.log(' Create published :', c.published, '| object published:', c.object.published);
  console.log(' Create to/cc     :', J(c.to), J(c.cc));
  console.log(' hosts of Create id and object id equal:', new URL(c.id).host === new URL(c.object.id).host, '| actor id:', 'https://localhost/u/alice');
  console.log(' ids are under the actor path /u/alice:', c.id.includes('/u/alice'), c.object.id.includes('/u/alice'));

  console.log('\n==== ACTIVITY-PUB-O12: Block ====');
  // bob posts a Note; alice blocks bob; bob then tries to interact with alice's object
  r = await post('/outbox/alice', { '@context': AS, type: 'Note', content: 'alice note', to: [PUB] }); items = await outbox('alice'); const aliceNote = items[0].object.id; const aliceAct = items[0].id;
  const likeBefore = await post('/inbox/alice', { '@context': AS, id: 'https://localhost/s/bob-like-1', type: 'Like', actor: 'https://localhost/u/bob', object: aliceAct, to: ['https://localhost/u/alice'] });
  console.log(' before block: Like from bob in alice inbox ->', likeBefore.status, '| alice inbox items:', (await get('/inbox/alice?page=true')).body.orderedItems.length);
  r = await post('/outbox/alice', { '@context': AS, type: 'Block', actor: 'https://localhost/u/alice', object: 'https://localhost/u/bob' });
  console.log(' alice posts Block of bob ->', r.status);
  const n0 = (await get('/inbox/alice?page=true')).body.orderedItems.length;
  for (const [label, act] of [
    ['Like of alice note', { '@context': AS, id: 'https://localhost/s/bob-like-2', type: 'Like', actor: 'https://localhost/u/bob', object: aliceAct, to: ['https://localhost/u/alice'] }],
    ['reply (Create with inReplyTo alice note)', { '@context': AS, id: 'https://localhost/s/bob-reply-1', type: 'Create', actor: 'https://localhost/u/bob', to: ['https://localhost/u/alice'], object: { id: 'https://localhost/o/bob-reply-obj', type: 'Note', attributedTo: 'https://localhost/u/dave', inReplyTo: aliceNote, content: 'reply', to: ['https://localhost/u/alice'] } }],
    ['Announce of alice note', { '@context': AS, id: 'https://localhost/s/bob-ann-1', type: 'Announce', actor: 'https://localhost/u/bob', object: aliceAct, to: ['https://localhost/u/alice'] }],
  ]) { const x = await post('/inbox/alice', act); const n1 = (await get('/inbox/alice?page=true')).body.orderedItems.length; console.log(` after block: ${label} -> HTTP ${x.status}; alice inbox items ${n0}->${n1}`); }
  const likes = await get(aliceAct.replace('https://localhost', '') + '/likes'); 
  console.log(' likes collection of the alice Create after block:', J(likes.body.totalItems !== undefined ? { totalItems: likes.body.totalItems } : likes.body));
  r = await post('/outbox/alice', { '@context': AS, type: 'Note', content: 'alice 2nd note', to: [PUB] });
  console.log(' what blocked bob still can do: GET alice note as anonymous ->', (await fetch(aliceNote.replace('https://localhost', B), { headers: acc })).status, '(server has no rule against reading public objects)');

  console.log('\n(bob is blocked by alice from here on, so dave is the sender)\n==== ACTIVITY-PUB-O5: status of an inbox POST ====');
  for (const [label, body, headers] of [
    ['valid Create from dave', { '@context': AS, id: 'https://localhost/s/o5-1', type: 'Create', actor: 'https://localhost/u/dave', to: ['https://localhost/u/alice'], object: { id: 'https://localhost/o/o5-1', type: 'Note', attributedTo: 'https://localhost/u/dave', content: 'x', to: ['https://localhost/u/alice'] } }, ct],
    ['same activity delivered again', { '@context': AS, id: 'https://localhost/s/o5-1', type: 'Create', actor: 'https://localhost/u/dave', to: ['https://localhost/u/alice'], object: { id: 'https://localhost/o/o5-1', type: 'Note', attributedTo: 'https://localhost/u/dave', content: 'x', to: ['https://localhost/u/alice'] } }, ct],
    ['body that is not an activity', { foo: 'bar' }, ct],
    ['valid activity, Content-Type text/plain', { '@context': AS, id: 'https://localhost/s/o5-2', type: 'Create', actor: 'https://localhost/u/dave' }, { 'Content-Type': 'text/plain' }],
    ['recipient does not exist (/inbox/nobody)', null, ct],
  ]) {
    const path = body === null ? '/inbox/nobody' : '/inbox/alice';
    const x = await post(path, body === null ? { '@context': AS, id: 'https://localhost/s/o5-3', type: 'Create', actor: 'https://localhost/u/dave', object: { type: 'Note', attributedTo: 'https://localhost/u/dave' } } : body, headers);
    console.log(` ${label} -> HTTP ${x.status}`);
  }

  console.log('\n==== ACTIVITY-PUB-O13: Update received in the inbox, same-origin check ====');
  const upd = async (label, activity) => { const x = await post('/inbox/alice', activity); console.log(` ${label} -> HTTP ${x.status}`); return x; };
  // object stored first so that there is something to update
  await post('/inbox/alice', { '@context': AS, id: 'https://localhost/s/o13-c', type: 'Create', actor: 'https://localhost/u/dave', to: ['https://localhost/u/alice'], object: { id: 'https://localhost/o/o13', type: 'Note', attributedTo: 'https://localhost/u/dave', content: 'v1', to: ['https://localhost/u/alice'] } });
  await upd('Update of same-origin object (id https://localhost/o/o13, attributedTo dave)', { '@context': AS, id: 'https://localhost/s/o13-u1', type: 'Update', actor: 'https://localhost/u/dave', to: ['https://localhost/u/alice'], object: { id: 'https://localhost/o/o13', type: 'Note', attributedTo: 'https://localhost/u/dave', content: 'v2', to: ['https://localhost/u/alice'] } });
  await upd('Update of object whose id is on ANOTHER origin (https://victim.example/o/1) but claims attributedTo dave', { '@context': AS, id: 'https://localhost/s/o13-u2', type: 'Update', actor: 'https://localhost/u/dave', to: ['https://localhost/u/alice'], object: { id: 'https://victim.example/o/1', type: 'Note', attributedTo: 'https://localhost/u/dave', content: 'forged', to: ['https://localhost/u/alice'] } });
  await upd('Transient Update: no id on the Update itself', { '@context': AS, type: 'Update', actor: 'https://localhost/u/dave', to: ['https://localhost/u/alice'], object: { id: 'https://localhost/o/o13', type: 'Note', attributedTo: 'https://localhost/u/dave', content: 'v3', to: ['https://localhost/u/alice'] } });
  await upd('Update with object attributed to someone else (alice)', { '@context': AS, id: 'https://localhost/s/o13-u4', type: 'Update', actor: 'https://localhost/u/dave', to: ['https://localhost/u/alice'], object: { id: 'https://localhost/o/o13b', type: 'Note', attributedTo: 'https://localhost/u/alice', content: 'x', to: ['https://localhost/u/alice'] } });
  const st = async (id) => { const o = await apex.store.getObject(id); return o ? J({ content: o.content, attributedTo: o.attributedTo }) : 'not in store'; };
  console.log(' store: https://localhost/o/o13 (v1 original, v2 same-origin update, v3 transient update):', await st('https://localhost/o/o13'));
  console.log(' store: https://localhost/o/o13b (object attributed to alice, sent by dave):', await st('https://localhost/o/o13b'));
  console.log(' store: https://victim.example/o/1 (foreign origin id):', await st('https://victim.example/o/1'));
  const o3 = await fetch(B + '/inbox/alice?page=true', { headers: acc }); 

  // setup of followers: carol follows alice; dave follows bob
  const follow = async (who, whom, id) => { await post('/inbox/' + whom, { '@context': AS, id: 'https://localhost/s/' + id, type: 'Follow', actor: 'https://localhost/u/' + who, object: 'https://localhost/u/' + whom, to: ['https://localhost/u/' + whom] }); await post('/outbox/' + whom, { '@context': AS, type: 'Accept', actor: 'https://localhost/u/' + whom, to: ['https://localhost/u/' + who], object: 'https://localhost/s/' + id }); };
  await follow('carol', 'alice', 'f1'); await follow('dave', 'bob', 'f2');
  console.log('\nfollowers of alice:', J(((await get('/followers/alice?page=true')).body.orderedItems||[]).map(a=>a.id)), '| followers of bob:', J(((await get('/followers/bob?page=true')).body.orderedItems||[]).map(a=>a.id)));
  console.log('\n==== ACTIVITY-PUB-O8 / O9: which addressed collections count (forwarding in the inbox; delivery of outbox activities) ====');
  // alice has a local follower: bob follows alice (accept so that followers collection is non-empty)
  delivered.length = 0;
  await post('/inbox/alice', { '@context': AS, id: 'https://localhost/s/o8-reply', type: 'Create', actor: 'https://localhost/u/dave', to: ['https://localhost/followers/alice'], object: { id: 'https://localhost/o/o8-reply', type: 'Note', attributedTo: 'https://localhost/u/dave', inReplyTo: aliceNote, content: 'reply to alice note, addressed to alice followers', to: ['https://localhost/followers/alice'] } });
  await new Promise((r) => setTimeout(r, 500));
  console.log(' O8 case 1: inbox gets reply (inReplyTo = alice local object) addressed to alice\'s followers collection -> forwarded deliveries:', J(delivered));
  delivered.length = 0;
  await post('/inbox/alice', { '@context': AS, id: 'https://localhost/s/o8-reply2', type: 'Create', actor: 'https://localhost/u/dave', to: ['https://remote.example/users/x/followers'], object: { id: 'https://localhost/o/o8-reply2', type: 'Note', attributedTo: 'https://localhost/u/dave', inReplyTo: aliceNote, content: 'reply', to: ['https://remote.example/users/x/followers'] } });
  await new Promise((r) => setTimeout(r, 500));
  console.log(' O8 case 2: same, but addressed to a collection of a remote server -> forwarded deliveries:', J(delivered));
  delivered.length = 0;
  await post('/inbox/alice', { '@context': AS, id: 'https://localhost/s/o8-reply3', type: 'Create', actor: 'https://localhost/u/dave', to: ['https://localhost/followers/bob'], object: { id: 'https://localhost/o/o8-reply3', type: 'Note', attributedTo: 'https://localhost/u/dave', inReplyTo: aliceNote, content: 'reply', to: ['https://localhost/followers/bob'] } });
  await new Promise((r) => setTimeout(r, 500));
  console.log(' O8 case 3: addressed to the followers collection of ANOTHER local actor (bob) -> forwarded deliveries:', J(delivered));
  delivered.length = 0;
  await post('/outbox/alice', { '@context': AS, type: 'Like', actor: 'https://localhost/u/alice', object: aliceAct, to: ['https://localhost/followers/bob'] });
  await new Promise((r) => setTimeout(r, 500));
  console.log(' O9: alice (C2S) addresses a Like to bob\'s followers collection (a collection NOT owned by alice) -> deliveries queued:', J(delivered));
  delivered.length = 0;
  await post('/outbox/alice', { '@context': AS, type: 'Like', actor: 'https://localhost/u/alice', object: aliceAct, to: ['https://localhost/followers/alice'] });
  await new Promise((r) => setTimeout(r, 500));
  console.log(' O9 control: addressed to alice\'s own followers collection (owned by alice) -> deliveries queued:', J(delivered));
  await stop(); process.exit(0);
})().catch((e) => { console.error('FAIL', e); process.exit(1); });
