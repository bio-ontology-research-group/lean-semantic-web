import './reg.mjs';
const H=await import('@bedrock/vc-delivery/lib/helpers.js');
// input: a failed verification as produced by the verifier API client inside vc-delivery (shape used by its verify.js)
const verifyResult={verified:false,presentationResult:{verified:false,results:[{verified:false,proof:{type:'DataIntegrityProof'}}]},credentialResults:[{verified:false,credential:{id:'urn:vc:1'},results:[{verified:false,proof:{type:'DataIntegrityProof'}}],statusResult:{results:[]}}]};
const out=H.buildVerifyPresentationResults({verifyResult});
console.log('top-level members of the verification result built by @bedrock/vc-delivery:',JSON.stringify(Object.keys(out)));
console.log('members of results:',JSON.stringify(Object.keys(out.results)),'; members of one credential entry:',JSON.stringify(Object.keys(out.results.credentials[0])));
for(const name of ['verified','document','warnings','errors','credential','problemDetails'])
  console.log(name.padEnd(15),JSON.stringify(out).includes('"'+name+'"')?'present in output':'not produced');
