import type { Thing, PropertyValue, WithContext } from "schema-dts";
// reading 1 of "a PropertyValue pair ('name','identifier')": properties name + identifier
const r1: WithContext<PropertyValue> = { "@context": "https://schema.org", "@type": "PropertyValue", name: "doi", identifier: "10.1000/182" };
// reading 2: the PropertyValue's own properties propertyID + value
const r2: WithContext<PropertyValue> = { "@context": "https://schema.org", "@type": "PropertyValue", propertyID: "doi", value: "10.1000/182" };
// as value of Thing.identifier, both readings
const t1: WithContext<Thing> = { "@context": "https://schema.org", "@type": "Thing", identifier: { "@type": "PropertyValue", name: "doi", identifier: "10.1000/182" } };
const t2: WithContext<Thing> = { "@context": "https://schema.org", "@type": "Thing", identifier: { "@type": "PropertyValue", propertyID: "doi", value: "10.1000/182" } };
// a mixture and a nonsense property
const t3: WithContext<Thing> = { "@context": "https://schema.org", "@type": "Thing", identifier: { "@type": "PropertyValue", name: "doi", value: "10.1000/182" } };
const bad: WithContext<PropertyValue> = { "@context": "https://schema.org", "@type": "PropertyValue", pair: "doi" };
