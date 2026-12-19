# Commands, batch c39 (work dir = .)

Tool: Hets 0.108.0 (hets-server, from the earlier new-dol-geo install under
<work>/newdefects/new-dol-geo, used read-only). It is the only open-source DOL
implementation found; no other DOL tool exists in pip/npm/Maven that could be installed and run offline.
No network use at all; HOME=$W/home, TMPDIR=$W/tmp; no Java tool used.

Wrapper `run.sh <case.dol> <outname> [hets options]` (runs from cases/, sets HOME and TMPDIR, filters the
harmless "Duplicate magic entry" noise, replaces the work path by <work>, saves to outputs/<outname>):
    hets-server -v2 [-O cases/gen -o th,graph.dot,pp.dol,xml] <case.dol>
Generated theories, dot graphs and XML development graphs are in cases/gen/.

Cases and outputs (id: case -> output):
- NDG-7:  cases/ndg7c.dol (also ndg7.dol, ndg7b.dol) -> outputs/NDG-7.hets-violating.txt (-o th,graph.dot,pp.dol,xml), NDG-7.hets-ext-strengths.txt, NDG-7.hets-ontology-def.txt
- NDG-8:  cases/ndg8.dol -> outputs/NDG-8.hets-ext.txt (dot/xml/pp excerpts appended)
- NDG-10: cases/ndg10.dol, ndg10b.dol, ndg10c.dol -> outputs/NDG-10.hets-network*.txt
- NDG-20: no tool; text search of the saved spec (python3 -I, regex over 22-047r1.html) -> outputs/NDG-20.doc-check.txt
- DOL-O12: cases/o12a-d.dol -> outputs/DOL-O12.*
- DOL-O13: cases/o13a.dol, o13b.dol -> outputs/DOL-O13.*  (-o th)
- DOL-O15: cases/o15a.dol, o15b.dol -> outputs/DOL-O15.*
- DOL-O17: cases/o17-*.dol -> outputs/DOL-O17.*
- DOL-O18: cases/o18a-e.dol, o18d-*.dol -> outputs/DOL-O18.*
- DOL-O19: not testable (no tool exposes sameName)
- DOL-O21: cases/o21a-f.dol -> outputs/DOL-O21.*
- DOL-O22: cases/o22a-d.dol -> outputs/DOL-O22.*
JSON built by mk.py (copies output lines verbatim from outputs/). Result: <work>/defectdata/tests/c39.json
