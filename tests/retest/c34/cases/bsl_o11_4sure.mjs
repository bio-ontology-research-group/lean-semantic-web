// VC-EXTRAS-O11: statusMessage entries - case of hex digits, leading zeros, duplicates. @4sure-tech/vc-bitstring-status-lists 0.1.0
import {BitstreamStatusList, createStatusListCredential, checkStatus} from '@4sure-tech/vc-bitstring-status-lists';
const URL_ = 'https://example.org/status/1';
const list = new BitstreamStatusList({statusSize: 4});
list.setStatus(0, 10);   // status value 10 = 0xa
list.setStatus(1, 1);
const listCred = await createStatusListCredential({id: URL_ + '#list', issuer: 'did:example:i', statusPurpose: 'message', statusList: list, statusSize: 4, validFrom: new Date('2020-01-01T00:00:00Z')});
listCred.credentialSubject.statusSize = 4;   // this library reads statusSize from the list credential
const mk = (idx, msgs, key) => ({'@context': ['https://www.w3.org/ns/credentials/v2'], id: 'urn:uuid:1', type: ['VerifiableCredential'], issuer: 'did:example:i',
  credentialSubject: {id: 'did:example:s', type: 'X'},
  credentialStatus: {type: 'BitstringStatusListEntry', statusPurpose: 'message', statusListIndex: String(idx), statusListCredential: URL_, statusSize: 4,
    statusMessage: msgs.map(([s, m]) => ({[key]: s, message: m}))}});
const run = async (label, idx, msgs, key = 'id') => {
  const r = await checkStatus({credential: mk(idx, msgs, key), getStatusListCredential: async () => listCred});
  console.log(`${label.padEnd(66)} status value ${r.status} -> statusMessage: ${JSON.stringify(r.statusMessage)}${r.error ? ' ERROR ' + r.error.message : ''}`);
};
console.log('(the library reads the message property called "id", the specification calls it "status")');
await run('value 10, entry written "0xa"', 0, [['0xa', 'lower']]);
await run('value 10, entry written "0xA" (upper case hex digit)', 0, [['0xA', 'upper']]);
await run('value 10, entry written "0x0a" (leading zero)', 0, [['0x0a', 'padded']]);
await run('value 1, entry written "0x1"', 1, [['0x1', 'plain']]);
await run('value 1, entry written "0x01" (leading zero)', 1, [['0x01', 'padded']]);
await run('value 1, two entries "0x1" and "0x1" (duplicate), first wins?', 1, [['0x1', 'first'], ['0x1', 'second']]);
await run('value 1, entries "0x01" and "0x1" (same number twice)', 1, [['0x01', 'first-padded'], ['0x1', 'second']]);
await run('value 1, only 3 entries for statusSize 4 (needs 16): accepted?', 1, [['0x0', 'a'], ['0x1', 'b'], ['0x2', 'c']]);
await run('value 1, entry written with the specification\'s property name "status"', 1, [['0x1', 'spec-form']], 'status');
