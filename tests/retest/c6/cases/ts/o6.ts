import type { Person } from "schema-dts";
const a: Person = { "@type": "Person", birthDate: "2020-01-31" };
const b: Person = { "@type": "Person", birthDate: "2020-W05-5" };
const c: Person = { "@type": "Person", birthDate: "2020-031" };
const d: Person = { "@type": "Person", birthDate: "20200131" };
const e: Person = { "@type": "Person", birthDate: "2020-02-31" };
const f: Person = { "@type": "Person", birthDate: "next Tuesday" };
const g: Person = { "@type": "Person", birthDate: new Date() };
