import base58, multibase
for h in ['00','0000','000001','00000102','0001020304','ff','00ff00']:
    b = bytes.fromhex(h)
    enc = base58.b58encode(b).decode()
    print(f'bytes {h:<10} base58 {enc:<8} base58.b58decode {base58.b58decode(enc).hex():<10} py-multibase decode {multibase.decode("z"+enc).hex()}')
