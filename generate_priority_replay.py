"""Generate native Lean finite comparisons against independent Python oracle."""
import argparse
from collections import Counter
from pathlib import Path
from priority_oracle import cases

ROOT=Path(__file__).resolve().parent

def list_nats(v):
    return "["+", ".join(map(str,v))+"]"

def render(row):
    group,ids,edges,rank,(status,maxima)=row
    pairs="["+", ".join(f"({h},{l})" for h,l in edges)+"]"
    rankfun=("fun a => " + "".join(f"if a = {k} then {v} else " for k,v in sorted(rank.items()))+"0") if rank else "fun _ => 0"
    rhs=f"Decision.{status}"+(f" {maxima[0]}" if status=="uniqueMaximal" else
         f" {list_nats(maxima)}" if status=="incomparableMaxima" else "")
    return f"#guard decide (graphDecision {list_nats(ids)} {pairs} ({rankfun}) = {rhs})"

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--out",type=Path,required=True)
    a=p.parse_args()
    rows=list(cases()); counts=Counter(x[0] for x in rows)
    out=[(ROOT/"HanbaliLegalInference.lean").read_text(),(ROOT/"ScopedControls.lean").read_text(),
         "namespace Hanbali.LegalInference.Generated"]
    out.extend(render(row) for row in rows)
    out.append(f'#eval "priority-oracle-replay: {len(rows)} graph comparisons (512 all, 384 permutation, 512 induced, 8 adversarial)"')
    out.append("end Hanbali.LegalInference.Generated")
    a.out.parent.mkdir(parents=True,exist_ok=True)
    a.out.write_text("\n".join(out)+"\n")
    print(dict(counts))
if __name__=="__main__":
    main()
