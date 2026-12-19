import type { Thing, Product } from "schema-dts";
const a: Product = { "@type": "Product", isFamilyFriendly: true };
const b: Product = { "@type": "Product", isFamilyFriendly: "True" };
const c: Product = { "@type": "Product", isFamilyFriendly: "https://schema.org/True" };
const d: Product = { "@type": "Product", isFamilyFriendly: "http://schema.org/True" };
const e: Product = { "@type": "Product", isFamilyFriendly: "true" };
const f: Product = { "@type": "Product", isFamilyFriendly: "yes" };
const g: Product = { "@type": "Product", isFamilyFriendly: 1 };
