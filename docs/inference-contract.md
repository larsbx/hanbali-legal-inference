# Inference contract v0.1

Input: an explicitly named interpretation profile, finite candidate set, source witnesses, evidence status, finite guard inputs with an unknown state, and independently justified coverage. The kernel represents candidates and outcomes parametrically. A future adapter must preserve question-indexed IDA records, including constraint-valued taklifi answers, wadi answers, suspended and no-ruling payloads; it must not replace the existing carrier with a new enumeration. Kernel editorial status and candidate selection remain distinct from the actual IDA registry admission and derivation environment.

A priority edge stores higher and lower candidate IDs plus a nonempty witness reference. Preflight rejects unknown IDs, self-edges, duplicate directed edges and cycles. This is not evidence validation; a matching witness reference does not make a graph applicable to a profile. The executable checker does **not** return a ruling.

A future proof-carrying priority certificate must establish source and profile binding, referential integrity, admitted evidence, acyclicity, and applicability; compare maximal candidates only within an explicitly justified active carrier. Missing facts, disputed priorities and incomplete carrier enumeration must remain visible. Never treat a failed or unknown guard as evidence for a competing ruling without an explicit justified rule.

## Target theorems and current boundary

- A valid finite acyclic priority graph has a maximal element for every nonempty induced candidate set.
- Permutation of a candidate list does not change the unresolved/conflict classification or the set of maximal candidates.
- Taking maximal candidates cannot invent new candidates; a selection is an input member with its original witness.
- A malformed, blocked or disputed policy cannot yield an effective priority decision.
- Adding unreviewed or incomplete evidence cannot strengthen justified authority, nor can a default justify the absence of blockers.
- Scope classification, selected ruling and validity remain separate; composition with IDA semantic operators requires an explicit correspondence theorem.

The [native finite priority implementation](finite-priority.md) establishes the scoped structural membership, rank-conditional maximal existence, unique-element permutation invariance and withholding theorems. The remaining semantic and actual authority/correspondence obligations are open.

The kernel's equality-consensus result is scoped to an externally pregrouped inquiry; it does not implement school precedence or admit a judgment. The kernel owns generic Candidate, EvidenceStatus, Outcome, GuardState and Coverage. This repository will own policy-specific authorization and priority certificates, not alternative copies of these primitives.
