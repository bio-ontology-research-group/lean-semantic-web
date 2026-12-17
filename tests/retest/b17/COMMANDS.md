# b17 commands (work dir = this directory; TMPDIR=./tmp)
Tools: ProvToolbox 2.5.0 (Maven jars via Maven 3.9.9 into tools/provtb/lib), prov (python) 3.3.1, ldpatch 0.9 (ported with lib2to3, rdflib 7.6.0),
pyldapi 4.2, Prez 4.7.5 (pyoxigraph), websub (npm) 0.7.1, @pubmahub/feeds 0.1.1 (node 24.24), Community Solid Server 7.3.1,
Node Solid Server (solid-server) 6.0.0 with @solid/acl-check 0.4.5, ldes-client 0.6.2 (node 22).
- PROV-N-O23: javac -cp 'tools/provtb/lib/*' -d tmp/cls cases/java/Conv.java; java -Xmx2g -cp 'tmp/cls:tools/provtb/lib/*' Conv cases/PROV-N-O23.<one|two|none|onenoattr>.provn ; tools/venv ... cases/run_o23_provpy.py
- LD-PATCH-O3: tools/venv/bin/python cases/run_ldpatch.py cases/LD-PATCH-O3.data.ttl cases/LD-PATCH-O3.<case>.ldp
- LDN-O15: node cases/LDN-O15.server.mjs (port 18795); node t1.mjs (websub) ; node24 t2.mjs (@pubmahub/feeds) from cases/LDN-O15.run-*.mjs
- CONNEG-PROFILE-O4: python cases/CONNEG-PROFILE-O4.run-pyldapi.py ; Prez on 127.0.0.1:18907 (SPARQL_REPO_TYPE=pyoxigraph_memory, data run/prez/data), bash cases/CONNEG-PROFILE-O4.run-prez.sh
- SOLID-WAC-O4: CSS file.json on :3170 (root ACL public), NSS --webid --auth oidc on https :3171; curl sequence in outputs/SOLID-WAC-O4.*.txt, ACLs cases/WAC-O4.*.acl.ttl
- SOLID-WAC-O6: NSS with --strict-origin --force-user https://me.example/#me; CSS with cases/css-debug-auth-file.json (header "Authorization: WebID https://me.example/#me"); script tmp/o6.sh
- SOLID-WAC-O8: same servers, script tmp/o8.sh, patches cases/SOLID-WAC-O8.*.n3
- TREE-LDES-O3: node cases/TREE-LDES-O3.server.mjs (:18921); bash cases/TREE-LDES-O3.run.sh (ldes-client --after/--before)
- NWX-17, PROV-N-O21: not run (untestable, see out file)
- note: outputs/TREE-LDES-O3.ldes-client.txt had NUL padding bytes (server log truncated while open) removed with tr -d '\000'; nothing else changed
