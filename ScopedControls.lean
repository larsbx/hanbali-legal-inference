/- This file is appended after the native module during replay.
   All records, evidence labels, source hashes, IDs and claims are synthetic. -/
namespace Hanbali.LegalInference.Synthetic

open Usul.IDA
open Hanbali.LegalInference

def s : Judgment.Scope :=
  ⟨1, ⟨true, true⟩, .legacy 7 .behavior, 11, 12, 13, 1, .ada⟩

def src : Judgment.SourceRef := ⟨1, List.replicate 32 0, 10, 0, 1, List.replicate 32 1⟩

def provenance : Judgment.Provenance :=
  ⟨src, 1, 1, .qat, true, [.nass], [], 1, "synthetic-fixture"⟩

def premise (scope : Judgment.Scope) (question answer : Nat) : Derivation.Premise :=
  ⟨9, ⟨1, 1, ⟨question, answer, scope, provenance⟩⟩⟩

def key : Derivation.ScopeKey := (premise s 0 31).key

def row (id rank : Nat) : Row :=
  ⟨id, rank, ⟨premise s 0 31, src, .attested⟩, .satisfied⟩

def edge (h l : Nat) : Edge := ⟨h, l, key, 1, src, .attested⟩

def good : Input :=
  ⟨key, 1, [0,1], [row 0 0, row 1 1], [edge 0 1], .certified⟩

#guard decide (decidePriority good = .uniqueMaximal 0)
#guard decide (decidePriority {good with rows := [row 1 1, row 0 0]} = .uniqueMaximal 0)
#guard decide (decidePriority {good with edges := []} = .incomparableMaxima [0,1])
#guard decide (decidePriority {good with edges := [edge 0 1, edge 1 0]} = .cyclic)
#guard decide (decidePriority {good with rows := [row 0 0]} = .incomplete)
#guard decide (decidePriority {good with coverage := .incomplete} = .incomplete)
#guard decide (decidePriority {good with expectedIds := [0,1,2]} = .incomplete)
#guard decide (decidePriority {good with expectedIds := [0,1,1]} = .incomplete)
#guard decide (decidePriority {good with rows := [row 0 0, row 1 1, row 1 1]} = .malformed)
#guard decide (decidePriority {good with edges := [edge 0 1, edge 0 1]} = .malformed)
#guard decide (decidePriority {good with edges := [edge 0 2]} = .malformed)
#guard decide (decidePriority {good with policyVersion := 0} = .malformed)
#guard decide (decidePriority {good with rows := [{row 0 0 with guard := .unknown}, row 1 1]} = .withheld)
#guard decide (decidePriority {good with rows := [{row 0 0 with guard := .blocked}, row 1 1]} = .withheld)
#guard decide (decidePriority {good with edges := [{edge 0 1 with status := .contested}]} = .withheld)
#guard decide (decidePriority {good with edges := [{edge 0 1 with status := .unreviewed}]} = .withheld)
#guard decide (decidePriority {good with edges := [{edge 0 1 with source := {src with sourceBytes := 0}}]} = .withheld)
#guard decide (decidePriority {good with rows := [⟨0,0,⟨premise s 0 0, src, .attested⟩,.satisfied⟩,row 1 1]} = .withheld)
#guard decide (decidePriority {good with rows := [⟨0,0,⟨premise s 0 32, src, .attested⟩,.satisfied⟩,row 1 1]} = .withheld)
#guard decide (decidePriority {good with rows := [⟨0,0,⟨premise s 0 31, {src with sourceId := 99}, .attested⟩,.satisfied⟩,row 1 1]} = .withheld)
#guard decide (decidePriority {good with edges := [{edge 0 1 with key := {key with questionCode := 4}}]} = .outOfScope)
#guard decide (decidePriority {good with edges := [{edge 0 1 with policyVersion := 2}]} = .outOfScope)
#guard decide (decidePriority {good with edges := [{edge 0 1 with key := {key with scope := {s with profileVersion := 2}}}]} = .outOfScope)
#guard decide (decidePriority {good with rows := [⟨0,0,⟨premise s 4 36,src,.attested⟩,.satisfied⟩,row 1 1]} = .outOfScope)
#guard decide (decidePriority {good with rows := [⟨0,0,⟨premise {s with time := 99} 0 31,src,.attested⟩,.satisfied⟩,row 1 1]} = .outOfScope)
#guard decide (decidePriority {good with rows := [], edges := [], expectedIds := []} = .empty)

#eval "scoped-priority-replay: 26 synthetic scope, evidence, omission and graph controls"
end Hanbali.LegalInference.Synthetic
