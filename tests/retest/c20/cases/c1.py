import didkit,asyncio
from pydid import DID
async def main():
    for s in ["did:example:123","DID:example:123","did:EXAMPLE:123","Did:example:123"]:
        print(repr(s).ljust(18),"pydid DID.is_valid ->",bool(DID.is_valid(s)))
        r=await didkit.resolve_did(s,"{}") if False else None
        try: await didkit.resolve_did(s,"{}")
        except Exception as e: print(repr(s).ljust(18),"didkit resolve_did ->",str(e)[:60])
asyncio.run(main())
