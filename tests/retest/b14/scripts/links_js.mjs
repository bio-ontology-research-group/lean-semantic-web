import LinkHeader from 'http-link-header'; import parse from 'parse-link-header'; import fs from 'fs';
for (const line of fs.readFileSync(process.argv[2],'utf8').split('\n').filter(Boolean)) {
  const [k, v] = line.split('\t'); console.log("CASE", k, v);
  try { const h = LinkHeader.parse(v); console.log("  http-link-header refs:", JSON.stringify(h.refs)); console.log("  http-link-header rel('next'):", JSON.stringify(h.rel('next'))); } catch (e) { console.log("  http-link-header ERROR", e.message); }
  try { console.log("  parse-link-header:", JSON.stringify(parse(v))); } catch (e) { console.log("  parse-link-header ERROR", e.message); }
}
