import type { OpeningHoursSpecification } from "schema-dts";
const a: OpeningHoursSpecification = { "@type": "OpeningHoursSpecification", opens: "08:00:00" };
const b: OpeningHoursSpecification = { "@type": "OpeningHoursSpecification", opens: "08:00:00.5Z" };
const c: OpeningHoursSpecification = { "@type": "OpeningHoursSpecification", closes: "24:00:00" };
const d: OpeningHoursSpecification = { "@type": "OpeningHoursSpecification", closes: "25:61:99" };
const e: OpeningHoursSpecification = { "@type": "OpeningHoursSpecification", closes: "late in the evening" };
const f: OpeningHoursSpecification = { "@type": "OpeningHoursSpecification", closes: 17 };
