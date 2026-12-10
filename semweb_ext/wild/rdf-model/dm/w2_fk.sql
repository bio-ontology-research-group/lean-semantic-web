CREATE TABLE "Addresses" ("ID" INT PRIMARY KEY, "city" VARCHAR(50), "state" CHAR(2));
CREATE TABLE "People" ("ID" INT PRIMARY KEY, "fname" VARCHAR(50), "addr" INT, FOREIGN KEY ("addr") REFERENCES "Addresses"("ID"));
INSERT INTO "Addresses" VALUES (18,'Cambridge','MA');
INSERT INTO "People" VALUES (7,'Bob',18);
INSERT INTO "People" VALUES (8,'Sue',NULL);
CREATE TABLE "Student" ("ID" INT PRIMARY KEY, "x" VARCHAR(10), FOREIGN KEY ("ID") REFERENCES "People"("ID"));
INSERT INTO "Student" VALUES (7,'s');
