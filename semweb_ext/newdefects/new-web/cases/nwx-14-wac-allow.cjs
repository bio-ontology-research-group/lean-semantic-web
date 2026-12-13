// NWX-14: WAC-Allow with an unrecognised access mode ("delete") and an unrecognised group ("team")
const { parse } = require('wac-allow');
for (const h of [
  'user="read write", public="read"',
  'user="read write delete", public="read"',
  'user="read", team="read", public="read"',
  'user="read" public="read"',
  'user=read',
]) {
  try { console.log(JSON.stringify(h), '->', JSON.stringify(Object.fromEntries(Object.entries(parse(h)).map(([k,v])=>[k,[...v]])))); }
  catch (e) { console.log(JSON.stringify(h), '-> ERROR', e.message); }
}
