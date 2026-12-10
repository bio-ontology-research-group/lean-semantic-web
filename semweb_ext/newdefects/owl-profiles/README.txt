Inputs, scripts and raw outputs for audit/semweb/newdefects/owl-profiles.md.
Set DATA to the directory that holds semweb-audit-scratch (here $DATA).
inputs/   functional-syntax (.ofn) and Turtle (.ttl) test inputs; ql-*.ofn = O4, elql-* = O3/O15, rl-*/rl16-* = O2/O16
java/     PC.java (profile checker for EL/QL/RL, one OWL API per run), PCS.java (QL summary over many files),
          run.sh (all five OWL API versions), scan.sh (QL scan of a file list with one version)
py/       rl.py, o10.py, o16.py: owlrl 7.6.2 and reasonable 0.4.4 (venv from the earlier audit, run with python -I)
out/      raw outputs
Class paths: $DATA/semweb-audit-scratch/newdefects/owl-profiles/deps/<owlapi-version>/lib (maven dependency:copy-dependencies,
maven 3.9.9 under the same directory; org.slf4j:slf4j-nop 1.7.36 added).
Commands:
  DATA=... java/run.sh QL inputs/ql-*.ofn            # O4, five OWL API versions
  java -jar $DATA/semweb-audit-scratch/owl-profiles/wild/jars/robot.jar validate-profile --profile QL --input inputs/ql-irreflexive.ofn   # ROBOT 1.9.11
  python -I py/rl.py o9|o10|o11 <ttl>; python -I py/o10.py inputs/o10-illtyped.ttl; python -I py/o16.py inputs/o16-top.ttl
