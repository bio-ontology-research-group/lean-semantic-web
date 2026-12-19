const vm="https://controller.example/123#key-456", doc="https://controller.example/123";
const u=new URL(vm);
console.log("node URL.hash:",JSON.stringify(u.hash),"-> doc id + fragment =",doc+u.hash);
