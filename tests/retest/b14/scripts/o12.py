import multibase
for s in ['f0000ab','f00ab','fab','z113x','z13x','z3x']:
    enc, data = multibase.decode(s), None
    print('py-multibase', s, '-> bytes', enc.hex(), '(length %d)' % len(enc), '| integer', int.from_bytes(enc,'big'))
