// In-memory stand-in for the MongoDB storage module (persistence only; all step logic stays in vc-delivery)
export async function insert(){ throw new Error('not used'); }
export async function get(){ throw new Error('not used'); }
export async function update(){ return true; }
export async function complete(){ return true; }
export async function setLastError(){ return true; }
