// Expand a frame with frameExpansion (jsonld.js option name: frameExpansion / isFrame). Usage: node expand_frame.js
const jsonld = require(process.env.JSONLD_JS);
const f = {"@context": {"@vocab": "http://ex.org/"}, "@type": "T", "@explicit": true, "@embed": "@never", "p": {"@explicit": true}};
(async () => {
  for (const o of [{frameExpansion: true}, {isFrame: true, keepFreeFloatingNodes: true}]) {
    try { console.log(JSON.stringify(o), JSON.stringify(await jsonld.expand(f, o))); } catch (e) { console.log(JSON.stringify(o), 'ERROR', e.message); }
  }
})();
