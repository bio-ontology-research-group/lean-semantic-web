import type { Book, Person, Role, Thing } from "schema-dts";
// Role as value of a property, carrying the qualified property
const a: Book = { "@type": "Book", author: { "@type": "Role", roleName: "editor", author: { "@type": "Person", name: "A" } } };
// Role used with a property that is not defined for Role: isbn belongs to Book
const b: Role = { "@type": "Role", isbn: "123" };
// Role as value of a property whose range is Text (name), and a node reference
const c: Thing = { "@type": "Thing", name: { "@type": "Role", roleName: "x" } };
const d: Thing = { "@type": "Thing", name: { "@id": "https://example.org/x" } };
// URL where Text is expected / IRI reference where URL is expected
const e: Thing = { "@type": "Thing", url: "https://example.org/x" };
const f: Thing = { "@type": "Thing", url: { "@id": "https://example.org/x" } };
const g: Thing = { "@type": "Thing", url: "relative/path#frag" };
const h: Thing = { "@type": "Thing", url: "not an iri at all" };
// Role as value of url
const i: Thing = { "@type": "Thing", url: { "@type": "Role", url: "https://example.org/x" } };
// URL / IRI-reference value for properties whose range is not Text/URL
import type { Offer, Book as Bk } from "schema-dts";
const j: Offer = { "@type": "Offer", seller: "https://example.org/org1" };
const k: Offer = { "@type": "Offer", seller: { "@id": "https://example.org/org1" } };
const l: Bk = { "@type": "Book", numberOfPages: "https://example.org/x" };
const m: Bk = { "@type": "Book", numberOfPages: { "@id": "https://example.org/x" } };
const n: Bk = { "@type": "Book", numberOfPages: { "@type": "Role", numberOfPages: 3, roleName: "x" } };
