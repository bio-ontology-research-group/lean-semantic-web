import { parse } from 'shaclc-parse';
import { Writer } from 'n3';
import fs from 'fs';
const text = fs.readFileSync(process.argv[2], 'utf8');
const quads = parse(text);
const w = new Writer({ prefixes: { sh: 'http://www.w3.org/ns/shacl#', ex: 'http://example.org/', xsd: 'http://www.w3.org/2001/XMLSchema#', rdf: 'http://www.w3.org/1999/02/22-rdf-syntax-ns#' } });
w.addQuads(quads);
w.end((e, r) => console.log(r));
