import didkit, asyncio, json
keys={'ed25519':'did:key:z6MkhaXgBZDvotDkL5257faiztiGiC2QtKLGpbnnEGta2doK','p256':'did:key:zDnaerDaTF5BXEavCrfRZEk316dpbLsfPDZ3WJ5hRTPFU2169','secp256k1':'did:key:zQ3shokFTS3brHcDQrn82RUDfCZESWL1ZdCEJwekUDPQiYBme','x25519':'did:key:z6LSbysY2xFMRpGMhb7tFTLMpeuPRaqaWM1yECx2AtzE3KCc'}
async def main():
    for n,d in keys.items():
        try:
            doc=json.loads(await didkit.resolve_did(d,'{}'))
            print('didkit',n,'-> OK verificationMethod count',len(doc.get('verificationMethod',[])),'keyAgreement:',json.dumps(doc.get('keyAgreement','none'))[:110])
        except Exception as e: print('didkit',n,'-> ERROR',str(e)[:100])
asyncio.run(main())
