import { discoverHubs } from '@pubmahub/feeds';
const base='http://127.0.0.1:18795';
for (const c of ['A','B','C','D']) {
  const r = await fetch(base+'/'+c);
  const bytes = new Uint8Array(await r.arrayBuffer());
  const link = r.headers.get('link');
  console.log(c, 'Link header:', link);
  console.log(c, JSON.stringify(discoverHubs({ bytes, headers: r.headers, url: base+'/'+c })));
}
