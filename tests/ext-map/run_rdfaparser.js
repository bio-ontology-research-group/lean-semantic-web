// usage: node run_rdfaparser.js file contentType
const {RdfaParser}=require('rdfa-streaming-parser'); const fs=require('fs');
const [f,ct]=process.argv.slice(2);
const p=new RdfaParser({baseIRI:'http://example.org/base',contentType:ct});
p.on('data',q=>console.log(`${q.subject.termType==='BlankNode'?'_:'+q.subject.value:'<'+q.subject.value+'>'} <${q.predicate.value}> ${q.object.termType==='Literal'?JSON.stringify(q.object.value)+(q.object.language?'@'+q.object.language:'')+(q.object.datatype.value.endsWith('#string')?'':'^^<'+q.object.datatype.value+'>'):(q.object.termType==='BlankNode'?'_:':'<')+q.object.value+(q.object.termType==='BlankNode'?'':'>')} .`));
p.on('error',e=>console.log('ERR',e.message));
fs.createReadStream(f).pipe(p);
