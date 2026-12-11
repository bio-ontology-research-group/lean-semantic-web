import canonize from 'rdf-canonize'; import fs from 'fs'; import path from 'path';
const out = process.argv[2];
for (const f of process.argv.slice(3)) {
  const n = path.basename(f).replace(/\.nq$/, '');
  let r; try { r = await canonize.canonize(fs.readFileSync(f, 'utf8'), {algorithm: 'RDFC-1.0', inputFormat: 'application/n-quads'}); } catch (e) { r = 'ERR ' + e.message.slice(0, 100) + '\n'; }
  fs.writeFileSync(`${out}/${n}.rdf-canonize`, r);
}
