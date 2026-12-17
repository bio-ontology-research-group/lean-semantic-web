import {JsonLdParser} from 'jsonld-streaming-parser';
import {readFileSync} from 'fs';
const XSD='http://www.w3.org/2001/XMLSchema#';
const cases = {
 'A value object, @value before @type (not a node object)': '{"@context":{"x":"http://ex/x"},"@id":"http://ex/s","x":{"@value":"1","@type":"'+XSD+'int"}}',
 'B term definition with @id before @type': '{"@context":{"x":{"@id":"http://ex/x","@type":"'+XSD+'int"}},"@id":"http://ex/s","x":"1"}',
 'C node object with @id before @type (control)': '{"@context":{"x":"http://ex/x"},"@id":"http://ex/s","@type":"http://ex/T","x":"1"}',
 'D node object with @type before @id, then context in nested node (control, ordered)': '{"@context":{"x":"http://ex/x"},"@type":"http://ex/T","@id":"http://ex/s","x":{"@id":"http://ex/o","x":"1"}}',
 'E node object with property before @context (control)': '{"@id":"http://ex/s","@context":{"x":"http://ex/x"},"x":"1"}',
};
for (const [name, doc] of Object.entries(cases)) for (const prof of [true,false]) {
  console.log('== '+name+'  [streamingProfile='+prof+']');
  console.log('input : '+doc);
  await new Promise(res => {
    const out=[];
    const p = new JsonLdParser({streamingProfile: prof});
    p.on('data', q => out.push(q.subject.value+' '+q.predicate.value+' '+q.object.value+(q.object.datatype?(' ^^'+q.object.datatype.value):'')));
    p.on('error', e => {console.log('ERROR : '+e.message.split('\n')[0]); res();});
    p.on('end', () => {console.log('quads : '+(out.length?'\n  '+out.join('\n  '):'none')); res();});
    p.write(doc); p.end();
  });
}
