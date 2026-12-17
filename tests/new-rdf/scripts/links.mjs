import LinkHeader from 'http-link-header'; import parse from 'parse-link-header';
const H = {
 combined: `<https://example.org/>; rel="start", <https://example.org/index>; rel="index"`,
 star:     `<https://example.org/t>; rel="x"; title="plain"; title*=UTF-8''%e2%82%ac%20rates`,
 starOnly: `<https://example.org/t>; rel="x"; title*=UTF-8''%e2%82%ac%20rates`,
};
for (const [k, v] of Object.entries(H)) {
  console.log("CASE", k, v);
  try { console.log("  http-link-header 2.0.0:", JSON.stringify(LinkHeader.parse(v).refs)); } catch (e) { console.log("  http-link-header ERROR", e.message); }
  try { console.log("  parse-link-header 2.0.0:", JSON.stringify(parse(v))); } catch (e) { console.log("  parse-link-header ERROR", e.message); }
}
