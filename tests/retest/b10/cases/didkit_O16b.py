import didkit, asyncio, json
async def main():
    d='did:key:z6MkhaXgBZDvotDkL5257faiztiGiC2QtKLGpbnnEGta2doK'
    doc=json.loads(await didkit.resolve_did(d,'{}')); print('didkit ed25519 fields:',list(doc.keys()))
    for opt in ['{"accept":"application/did+ld+json"}']:
        try:
            doc=json.loads(await didkit.resolve_did(d,opt)); print(opt,list(doc.keys()))
        except Exception as e: print(opt,'ERR',e)
asyncio.run(main())
