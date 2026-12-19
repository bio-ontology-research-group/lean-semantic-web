// stubs ONLY the MongoDB-backed storage module of @bedrock/vc-delivery with an in-memory one
import {pathToFileURL} from 'node:url';
export async function resolve(spec, ctx, next){
  if(/storage\/exchanges\.js$/.test(spec) && ctx.parentURL?.includes('vc-delivery')) return {url:pathToFileURL(process.cwd()+'/memexchanges.mjs').href, shortCircuit:true};
  return next(spec, ctx);
}
