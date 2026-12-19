// Starts activitypub-express 4.4.2 on a local mongod (started separately) (test fixture around the real library; no own AP logic)
const express = require('express');
const { MongoClient } = require('mongodb');
const ActivitypubExpress = require('activitypub-express');
module.exports = async function start(port) {
  const routes = { actor: '/u/:actor', object: '/o/:id', activity: '/s/:id', inbox: '/inbox/:actor', outbox: '/outbox/:actor',
    followers: '/followers/:actor', following: '/following/:actor', liked: '/liked/:actor', shares: '/s/:id/shares', likes: '/s/:id/likes',
    collections: '/u/:actor/c/:id', blocked: '/u/:actor/blocked', rejections: '/u/:actor/rejections', rejected: '/u/:actor/rejected' };
  const app = express();
  const apex = ActivitypubExpress({ name: 'apex-test', version: '1', domain: 'localhost', actorParam: 'actor', objectParam: 'id', activityParam: 'id', routes,
    endpoints: { proxyUrl: 'https://localhost/proxy' } });
  app.use(express.json({ type: apex.consts.jsonldTypes }), express.urlencoded({ extended: true }), apex);
  const authz = (req, res, next) => { res.locals.apex.authorized = true; next(); };   // stands in for the login layer (the owner is always authorised)
  app.route(routes.inbox).get(authz, apex.net.inbox.get).post(apex.net.inbox.post);
  app.route(routes.outbox).get(authz, apex.net.outbox.get).post(authz, apex.net.outbox.post);
  app.get(routes.actor, apex.net.actor.get);
  app.get(routes.followers, authz, apex.net.followers.get);
  app.get(routes.object, apex.net.object.get);
  app.get(routes.activity, apex.net.activityStream.get);
  app.get(routes.likes, apex.net.likes.get);
  app.get(routes.liked, authz, apex.net.liked.get);
  app.get(routes.blocked, authz, apex.net.blocked.get);
  const client = new MongoClient('mongodb://127.0.0.1:27117'); await client.connect();
  await client.db('t' + Date.now()).dropDatabase();
  apex.store.db = client.db('t' + Date.now());
  const alice = await apex.createActor('alice', 'Alice', 'alice');
  const bob = await apex.createActor('bob', 'Bob', 'bob');
  await apex.store.setup(alice);
  await apex.store.saveObject(bob);
  const carol = await apex.createActor('carol', 'Carol', 'carol');
  await apex.store.saveObject(carol);
  const dave = await apex.createActor('dave', 'Dave', 'dave');
  await apex.store.saveObject(dave);
  const server = await new Promise((r) => { const s = app.listen(port, '127.0.0.1', () => r(s)); });
  return { apex, alice, bob, stop: async () => { server.close(); await client.close(); } };
};
