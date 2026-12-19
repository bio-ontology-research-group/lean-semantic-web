const H = './npm/node_modules/';
const Hyperid = require(H+'hyperid');
// intended character set of WebSub 5.3 (reading the hex ranges as written with x): + , - . / 0-9 , = , A-Z , _ , a-z
const intended = /^[+\x2D-\x39=A-Z_a-z]+$/;
// literal reading of "[#2D-#x39]": not a valid hex range; if "#2D" is taken as plain text the range would start at '#'(0x23)
const literal = /^[+#-\x39=A-Z_a-z]+$/;
const hub = Hyperid();
let chars = new Set(), bad = 0, ex = [];
for (let i=0;i<20000;i++){ const c = hub(); for (const ch of c) chars.add(ch); if(!intended.test(c)) bad++; if (i<3) ex.push(c); }
console.log('websub-hub 0.0.9 (hyperid', require(H+'hyperid/package.json').version+') examples:', ex.join('  '));
console.log('  20000 challenges; outside intended set:', bad, '; distinct chars used:', [...chars].sort().join(''));
