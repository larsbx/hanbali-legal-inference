# Native finite scoped precedence

First automated implementation increment for [HB-F04](https://github.com/larsbx/hanbali-legal-inference/issues/1).

The canonical inputs are the exact pinned IDA and shared Hanbali kernel.
The checked [receipt](../evidence/inference-native-proof-receipt.json) includes
eight exact source Git blob/byte digests, the Lean toolchain, generated fixture
and log digests, and named axiom footprints. The related upstream FiniteGrounded,
Tarjih and Taarud source files were acquired as research references; no
correspondence to those distinct inference engines is asserted.

## Semantics and trust boundary

A structural edge points from a higher to a lower ID. The new typed evaluator
requires an explicitly supplied **transitive relation on the finite carrier**
and a strict rank certificate (higher rank number is worse for this
topological-witness check only). It never chooses the lowest numeric rank as a
winner. The earlier general DAG preflight remains unchanged; a nontransitive
DAG is not silently completed into a sourced strict order. If future source
policy requires transitive composition, it must explicitly justify that
operation.

Maximal IDs are the input IDs with no incoming declared edge from the induced
carrier. The result distinguishes malformed structure or rank/order certificate,
a detected positive-length cycle, empty carrier, unique maximal ID and
incomparable maxima. The bounded walk detector permits positive lengths up to
the carrier size. Its verified rank-incompatibility property excludes a cycle
for accepted rank certificates; universal completeness of bounded detection is
not claimed in this increment. Exhaustive three-vertex finite controls
independently check cycle detection and transitivity.

For the scoped evaluator, each candidate retains the actual upstream
`Derivation.Premise` in the shared kernel's `Candidate` wrapper. The full
`Derivation.ScopeKey` contains exact question ID/code plus subject, target,
context, time, profile, profile version and domain. Edge scopes and policy
versions must match exactly. Coverage must be externally supplied as certified
and the separately supplied expected IDs must match the observed finite
carrier. Even a coherent finite expected-inventory check cannot establish
completeness of all historical alternatives.

Every row must have a matching structurally well-formed source reference,
candidate status `attested` as an *external* input, a satisfied guard, and a
typed known upstream record. No-ruling/suspended payloads, contested/unreviewed
edges, unresolved guards, missing or malformed source evidence and mismatched
scopes withhold the result instead of strengthening another row. A real source
authentication, reviewer attestation, priority-rule entitlement and full IDA
admission are not manufactured. All such labels in the scoped fixtures are
explicitly synthetic conditional assumptions. The result contains candidate
IDs (not a Hukm, not a validity judgment, not Dung acceptance), and a report
retains the original full input.

## Kernel-checked results and independent replay

Seventeen named local Lean theorems cover exact maximal membership and
incomparability, permutation of maximal sets and unique maxima, existence under
a strict rank certificate, bounded walks increasing rank and excluding cycles,
exact graph uniqueness and its permutation invariance, original input
retention and fail-closed coverage/scope/evidence prerequisites. Scoped
`uniqueMaximal` implies membership and a singleton maximal set. Only the
standard axioms `propext` and `Quot.sound` occur; no `sorryAx` or
`Classical.choice`.

An independently implemented standard-library Kahn/indegree oracle generates
1,416 executable Lean comparisons (512 all directed three-vertex graphs, 384
loop-free graph permutations, 512 induced-carrier cases, eight adversarial
cases). Twenty-six separately constructed scoped Lean controls cover omitted
and duplicate IDs, cycles, incomparable alternatives, wrong question/profile/
time/policy, unknown/blocked guards, disputed source edges, invalid numeric
rank, missing/suspended answers, and source-reference mismatch; graph
adversaries separately cover malformed ranks. Twelve Python unit controls
include the existing preflight, independent oracle and fail-closed receipt
reader. Finite comparisons do not replace the universal Lean theorems.

Local replay used the previously staged pinned source imports and exact Lean
4.34.1, not a fresh hosted checkout. Actual CI requires a cold pinned Lake
build, verifies Git checkout revisions and repeats the strict replay and scoped
axiom audit.

```sh
python3 -m unittest discover -s tests -v
lake build
python3 generate_priority_replay.py --out build/priority/HanbaliPriorityReplay.lean
lake env lean -DwarningAsError=true build/priority/HanbaliPriorityReplay.lean > build/priority/lean-replay.log
python3 audit_priority.py --check-pins build/priority/lean-replay.log
```

Remaining: source-bound priority-certificate construction with independent
evidence and coverage, explicit applicability/exclusion, actual canonical
Tarjih/reconciliation and Dung comparison, and actual IDA admission and
derivation correspondence. This structural module is a provisional research
artifact. Final source and product authentication is deferred to the
[Alpha gate](https://github.com/larsbx/hanbali-formalization/issues/2).

## Coordinator handoff

Five explicitly partial [worker reports](../evidence/inference-worker-reports.json)
bind actual acquisition, interface extraction, structural model, mathematical
proof and local replay artifacts to the exact coordinator plan. The combined
[handoff receipt](../evidence/inference-worker-handoff.json) replays the two
previous corpus and five previous ontology worker reports without altering
their artifact bytes or receipt digests. Twelve candidate artifacts are now
reported in that snapshot. Inference integration remains gated by the shared
kernel replay prerequisite; the corpus model and provisional ontology
integration remain runnable. No hosted acceptance or Alpha authorization is
asserted. The worker revision descriptor refers to the implementation/evidence
commit, not the subsequent record-only handoff commit.
