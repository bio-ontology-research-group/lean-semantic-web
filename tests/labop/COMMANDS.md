# LabOP: tests on the reference implementation

Implementation: `labop` 1.0a2 (Bioprotocols/labop, commit 2e2bd88, 2 January 2024), installed
from the clone in `labop/upstream/labop` into a Python 3.11.14 environment with sbol3 1.2.0.post0,
sbol-factory 1.1.2, rdflib 6.3.2, tyto 1.4, xarray 2026.9.0, container-ontology 1.0.0
(Bioprotocols/container-ontology, commit e699f03), ipython. It is the only implementation of the
language; "divergence between implementations" therefore cannot occur, and each test compares
the implementation with the text.

```bash
cd labop/upstream
uv venv -p 3.11 .venv
uv pip install -p .venv/bin/python pip setuptools wheel sbol3 sparqlwrapper python-dateutil \
   sbol-factory requests graphviz "tyto>=1.3" numpy openpyxl "pint>=0.18" "xarray>=0.20.2" \
   pytest parameterized pandas lxml_html_clean requests_html ipython ipywidgets
.venv/bin/python -m pip install --no-deps ./container-ontology
.venv/bin/python -m pip install --no-deps -e ./labop
cd ../../tests/labop
PY=../../labop/upstream/.venv/bin/python
python3 ../../labop/scripts/extract_spec.py ../../labop/upstream/labop-specification > ../../labop/spec-model.json
$PY diff_spec_ontology.py ../../labop/spec-model.json ../../labop/upstream/labop/labop/inner/labop.ttl \
    ../../labop/upstream/labop/uml/inner/uml.ttl > outputs/diff-spec-ontology.txt
$PY run_execution.py outputs/execution > outputs/execution-report.txt
$PY run_samples.py > outputs/samples-report.txt
$PY run_uris.py > outputs/uris-report.txt
```

| Script | What it does | Output | Defects |
|---|---|---|---|
| `diff_spec_ontology.py` | compares the class and property tables of the text with the two ontology files the implementation loads | `outputs/diff-spec-ontology.txt` | LABOP-1, 4, 5, 6, 7, 8, 31, 36 |
| `run_execution.py` | builds a protocol with a decision node, executes it, and inspects the execution record (also while it is in progress) | `outputs/execution-report.txt`, `outputs/execution/` (the N-Triples file written) | LABOP-1, 2, 3, 4, 7, 8, 23 |
| `run_samples.py` | sample arrays, masks and sample data with wrong dimensions; first-event flags of the timing extension | `outputs/samples-report.txt` | LABOP-6, 14, 30, 31 |
| `run_uris.py` | URL rules, displayId, rdf:type statements, PROV namespace, serialisation formats | `outputs/uris-report.txt` | LABOP-11, 12, 13 |

The install step with `uv pip install -e ./labop` alone fails, because `setup.py` names the
container ontology by a URL that ends in `/tarball/main`; hence the three separate steps.
