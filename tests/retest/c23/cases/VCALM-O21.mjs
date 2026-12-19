import {negotiateCryptosuite} from '@interop/wallet-request';
import {cryptosuite as eddsa} from '@digitalbazaar/eddsa-rdfc-2022-cryptosuite';
import {cryptosuite as ecdsa} from '@digitalbazaar/ecdsa-rdfc-2019-cryptosuite';
import {Ed25519Signature2020} from '@digitalbazaar/ed25519-signature-2020';
console.log('Cryptosuite names declared by the Digital Bazaar suites: eddsa package ->',JSON.stringify(eddsa.name),'; ecdsa package ->',JSON.stringify(ecdsa.name));
console.log('Digital Bazaar Ed25519Signature2020 class: suite type =',JSON.stringify(new Ed25519Signature2020().type));
for(const [label,acc] of [['Example 15 whole list [eddsa-rdfc-2022, ed25519-2020]',[{cryptosuite:'eddsa-rdfc-2022'},{cryptosuite:'ed25519-2020'}]],['Example 15 value {"cryptosuite":"ed25519-2020"}',[{cryptosuite:'ed25519-2020'}]],['{"cryptosuite":"eddsa-rdfc-2022"}',[{cryptosuite:'eddsa-rdfc-2022'}]],['{"cryptosuite":"Ed25519Signature2020"} (legacy name from 3.4.3.1)',[{cryptosuite:'Ed25519Signature2020'}]],['string shorthand "ed25519-2020"',['ed25519-2020']]]){
  const r=negotiateCryptosuite([{type:'QueryByExample',credentialQuery:{example:{type:'X'}},acceptedCryptosuites:acc}]);
  console.log('@interop/wallet-request negotiateCryptosuite with acceptedCryptosuites =',label,'->',r===undefined?'no suite chosen (undefined)':r);
}
