# Hanbali legal inference

Evidence-qualified, profile-relative inference over the shared Hanbali kernel and existing Islamic Deontic Algebra (IDA). This repository separates provenance checks, candidate applicability, coverage and conflict resolution. It neither duplicates the algebra's ruling carrier nor computes an authoritative school ruling solely from an encoded candidate.

## Staged semantics

1. Bind an edition-specific witness to a proposed claim and interpretation profile.
2. Check declared facts, sabab, shart and mani' in the adopted profile; retain unknown inputs.
3. Check completeness independently from the absence of evidence; in worship, authorization must be explicit. Transactional default permission is a *conditional candidate*, not an override of established restrictions or an automatic valid contract.
4. Keep all relevant conflicting narrations and their respective review statuses; do not collapse disagreement into legal invalidity.
5. Apply a **reviewed profile-specific policy** only to appropriate candidates. Validate precedence graphs and evidence separately. Unknown or contested priority and malformed/cyclic policy must not produce a selected ruling.
6. Return an evidence-bearing outcome (unresolved, selected or conflict). A selected output is conditional on the profile, evidence and coverage; it is not a fatwa.

## Initial executable contract

The [native finite scoped precedence model](docs/finite-priority.md) now implements and proves structural maximality, enumeration invariance, rank-certified existence, and withheld outcomes for incomplete scope/evidence. Candidate selection is additionally gated by the shared kernel's versioned finite-coverage and scope-classification receipts; declared/replayed candidate and policy-edge inventories must match exactly. Graph eligibility does not authorize its edges. No priority rule has been bound to a real Hanbali source or admitted judgment; doctrinal resolution and corpus closure remain open.

```sh
python -m unittest discover -s tests -v
```

See [inference boundary](docs/inference-contract.md), [obligations](docs/obligations.md), [kernel](https://github.com/larsbx/hanbali-formal-kernel/tree/c73899225dca4ec35b4cb03d350786a784b4dc36), and [IDA](https://github.com/larsbx/usul-al-fiqh-deontic-circuits/tree/6df5be0b5d12bd36a0696a9052fc90b9b08e28e9).

## Canonical upstream

The [existing IDA implementation](https://github.com/larsbx/usul-al-fiqh-deontic-circuits/tree/6df5be0b5d12bd36a0696a9052fc90b9b08e28e9) is pinned in [upstream-lock.json](upstream-lock.json) at `6df5be0b5d12bd36a0696a9052fc90b9b08e28e9` (Lean 4.34.1). It already includes question-indexed judgments, source/derivation records, registry admission and Hadith modules. This repository adds a distinct research contract; it does not duplicate those definitions or claim independent Lean verification.
