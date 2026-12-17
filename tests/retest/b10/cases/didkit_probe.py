import didkit, asyncio, json, sys
print('didkit', didkit.get_version() if hasattr(didkit,'get_version') else '')
K='z6MkhaXgBZDvotDkL5257faiztiGiC2QtKLGpbnnEGta2doK'
async def main():
    for did in ['did:key:'+K,'did:key:1:'+K]:
        try:
            r=await didkit.resolve_did(did,'{}')
            print(did[:22],'->',r[:300])
        except Exception as e: print(did[:22],'-> ERROR',str(e)[:200])
asyncio.run(main())
