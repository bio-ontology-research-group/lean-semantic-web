const rel=require('url-relative');
const target='http://example.com/crate255/other.txt';
for (const from of ['http://example.com/crate255/ro-crate-metadata.json','http://example.com/crate123/ro-crate-metadata.json']) {
  const r=rel(from,target);
  console.log('url-relative: from',from,'to',target,'=>',r);
  console.log('   node URL resolve of that result against from =>', new URL(r,from).href);
}
const printed='../create255/other.txt';
console.log('node URL: resolving the printed text', printed,'against http://example.com/crate123/ro-crate-metadata.json =>', new URL(printed,'http://example.com/crate123/ro-crate-metadata.json').href);
