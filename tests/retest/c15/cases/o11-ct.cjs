const ct=require("content-type"); console.log("content-type npm", require("content-type/package.json").version);
for (const s of [" application/td+json","application/td+json"]) { try{console.log(JSON.stringify(s),"->",JSON.stringify(ct.parse(s)))}catch(e){console.log(JSON.stringify(s),"-> ERROR",e.message)} }
const {parseTD}=require("@node-wot/td-tools"); const t=parseTD(require("fs").readFileSync("o11.td.json","utf8")); console.log("node-wot td-tools 0.9.0 parseTD link types:",JSON.stringify(t.links.map(l=>l.type)));
