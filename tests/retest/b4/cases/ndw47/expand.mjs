import { createRequire } from 'module';
const require = createRequire(process.argv[2] + '/');
const { parseTemplate } = require("url-template");
console.log("url-template 3.1.1 :", parseTemplate("/csvm?file={url}").expand({ url: "http://example.org/south-west/devon.csv" }));
