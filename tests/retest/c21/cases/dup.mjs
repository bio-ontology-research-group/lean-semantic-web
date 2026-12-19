import jsonld from 'jsonld'; import {readFileSync} from 'fs';
const d=JSON.parse(readFileSync('../cases/dupkey.json','utf8'));
d['@context']={'@vocab':'https://ex/#','id':'@id'};
const ex=await jsonld.expand(d); console.log("jsonld.js expand: @id =",ex[0]['@id']);
