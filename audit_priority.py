"""Exact local native theorem endpoint and finite replay receipt audit."""
import json
import re
import subprocess
import sys
from pathlib import Path

EXPECTED = {"Hanbali.LegalInference." + n for n in (
    "maximal_mem_iff","maximal_incomparable","maximal_perm","unique_maximal_perm",
    "exists_min_rank","maximal_exists_of_rank","walk_rank","rank_excludes_cycle",
    "classify_unique_iff","graph_unique_exact","graph_unique_iff","graph_unique_perm",
    "report_retains_input","unique_requires_checked_carrier","unique_requires_valid_receipts","incomplete_withheld",
    "out_of_scope_withheld","evidence_withheld")}
MARKERS = (
    '"scoped-priority-replay: 30 synthetic scope, evidence, receipt, omission and graph controls"',
    '"priority-oracle-replay: 1416 graph comparisons (512 all, 384 permutation, 512 induced, 8 adversarial)"',
)
PINS = {"hanbaliFormalKernel":"c73899225dca4ec35b4cb03d350786a784b4dc36",
        "usul":"6df5be0b5d12bd36a0696a9052fc90b9b08e28e9"}
RECEIPT = re.compile(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",re.MULTILINE)


def audit(text):
    seen=set()
    for name, axioms in RECEIPT.findall(text):
        if name not in EXPECTED or name in seen:
            raise ValueError("Unknown or duplicate proof endpoint: "+name)
        if {x.strip() for x in axioms.split(",") if x.strip()} - {"propext","Quot.sound"}:
            raise ValueError("Forbidden axiom: "+name)
        seen.add(name)
    if seen != EXPECTED or any(text.splitlines().count(m) != 1 for m in MARKERS):
        raise ValueError("Missing scoped endpoint or finite replay receipt")


def pins():
    manifest=json.loads(Path("lake-manifest.json").read_text())
    packages=manifest["packages"]
    if len(packages)!=len(PINS) or {p["name"] for p in packages} != set(PINS):
        raise ValueError("Unexpected Lake dependency closure")
    for p in packages:
        name=p["name"]
        if p["type"]!="git" or p["rev"]!=PINS[name]:
            raise ValueError("Unpinned Lake package "+name)
        observed=subprocess.check_output(["git","-C",str(Path(manifest["packagesDir"])/name),
                                          "rev-parse","HEAD"],text=True).strip()
        if observed!=PINS[name]:
            raise ValueError("Git checkout mismatch "+name)
    print("Verified exact shared-kernel and IDA Git checkouts")


if __name__=="__main__":
    if len(sys.argv)==3 and sys.argv[1]=="--check-pins":
        pins()
        log=sys.argv[2]
    elif len(sys.argv)==2:
        log=sys.argv[1]
    else:
        raise SystemExit("usage: audit_priority.py [--check-pins] replay.log")
    audit(Path(log).read_text())
    print("Audited 18 scoped theorem endpoints; 1416 graph and 30 scoped fixture checks")
