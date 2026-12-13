const {MicrodataRdfParser}=require('microdata-rdf-streaming-parser'); const fs=require('fs');
const p=new MicrodataRdfParser({baseIRI:'http://example.org/base'}); let n=0;
p.on('data',q=>{n++; if(n<=40) console.log(q.subject.value+' '+q.predicate.value+' '+q.object.value+(q.object.datatype?' ^^'+q.object.datatype.value:''));});
p.on('error',e=>console.log('ERROR '+e.constructor.name+': '+String(e.message).slice(0,100)));
p.on('end',()=>console.log('END triples='+n));
fs.createReadStream(process.argv[2]).pipe(p);
