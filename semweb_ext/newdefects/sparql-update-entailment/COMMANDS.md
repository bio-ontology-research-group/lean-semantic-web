Update: update/runners/run_all.sh <case> runs cases/<case>.trig (optional) + cases/<case>.ru on Jena 6.3.0 (in-memory map, TIM, TDB2), RDF4J 5.3.2 MemoryStore, rdflib 7.6.0, pyoxigraph 0.5.14. Outputs in update/out/ (part1 = WITH/USING, part2 = rest, using_remote = USING IRI served from 127.0.0.1:18765, ins_unbound).
Entailment: entail/runners/EntJena.java, EntRdf4j.java, ent_owlrl.py (owlrl 7.6.2); outputs in entail/out/.
Java sources are compiled with javac -proc:none against the jars of the earlier audit (Jena 6.3.0, RDF4J 5.3.2).
