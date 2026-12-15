import HanbaliFormalKernel

/-!
Finite structural precedence relative to a supplied candidate carrier and
strict-order/rank certificate. This is not Tarjih, Dung acceptance, or an
IDA judgment: the only selection is a provisional candidate identifier.
-/
namespace Hanbali.LegalInference

open Usul.IDA

abbrev Rel := Nat → Nat → Bool

/-- Undominated inputs in the induced carrier. No ranking-based tiebreak. -/
def maximalIds (ids : List Nat) (higher : Rel) : List Nat :=
  ids.filter fun a => !(ids.any fun b => higher b a)

theorem maximal_mem_iff (ids : List Nat) (higher : Rel) (a : Nat) :
    a ∈ maximalIds ids higher ↔ a ∈ ids ∧ ∀ b ∈ ids, higher b a = false := by
  rw [maximalIds, List.mem_filter]
  constructor
  · rintro ⟨hm, hn⟩
    have hf : (ids.any fun b => higher b a) = false := by
      cases h : (ids.any fun b => higher b a) <;> simp_all
    exact ⟨hm, fun b hb => Bool.eq_false_iff.mpr (List.any_eq_false.mp hf b hb)⟩
  · rintro ⟨hm, hn⟩
    have hf : (ids.any fun b => higher b a) = false :=
      List.any_eq_false.mpr (fun b hb => Bool.eq_false_iff.mp (hn b hb))
    exact ⟨hm, by simp [hf]⟩

theorem maximal_incomparable {ids : List Nat} {higher : Rel} {a b : Nat}
    (ha : a ∈ maximalIds ids higher) (hb : b ∈ maximalIds ids higher) :
    higher a b = false ∧ higher b a = false := by
  have ha' := (maximal_mem_iff ids higher a).mp ha
  have hb' := (maximal_mem_iff ids higher b).mp hb
  exact ⟨hb'.2 a ha'.1, ha'.2 b hb'.1⟩

theorem maximal_perm {xs ys : List Nat} (perm : xs.Perm ys) (higher : Rel) :
    (maximalIds xs higher).Perm (maximalIds ys higher) := by
  unfold maximalIds
  have hp : (fun a => !(xs.any fun b => higher b a)) =
      (fun a => !(ys.any fun b => higher b a)) := by
    funext a
    rw [perm.any_eq]
  rw [hp]
  exact perm.filter _

theorem unique_maximal_perm {xs ys : List Nat} (perm : xs.Perm ys)
    (higher : Rel) (a : Nat) :
    maximalIds xs higher = [a] ↔ maximalIds ys higher = [a] := by
  constructor
  · intro h
    have hp := maximal_perm perm higher
    rw [h] at hp
    exact (hp.singleton_eq).symm
  · intro h
    have hp := maximal_perm perm.symm higher
    rw [h] at hp
    exact (hp.singleton_eq).symm

/-- Rank is only a topological witness, never a preference score. -/
def RankStrict (ids : List Nat) (higher : Rel) (rank : Nat → Nat) : Prop :=
  ∀ a ∈ ids, ∀ b ∈ ids, higher a b = true → rank a < rank b

instance (ids : List Nat) (higher : Rel) (rank : Nat → Nat) :
    Decidable (RankStrict ids higher rank) := by
  unfold RankStrict
  infer_instance

theorem exists_min_rank (ids : List Nat) (rank : Nat → Nat) (hne : ids ≠ []) :
    ∃ a ∈ ids, ∀ b ∈ ids, rank a ≤ rank b := by
  induction ids with
  | nil => contradiction
  | cons a rest ih =>
    by_cases hr : rest = []
    · subst rest
      refine ⟨a, by simp, ?_⟩
      intro b hb
      have he : b = a := by simpa using hb
      subst b
      exact Nat.le_refl _
    · obtain ⟨b, hb, hmin⟩ := ih hr
      by_cases hab : rank a ≤ rank b
      · refine ⟨a, by simp, ?_⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact Nat.le_refl _
        · exact Nat.le_trans hab (hmin c hc)
      · refine ⟨b, List.mem_cons_of_mem _ hb, ?_⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · omega
        · exact hmin c hc

theorem maximal_exists_of_rank {ids : List Nat} {higher : Rel} {rank : Nat → Nat}
    (hne : ids ≠ []) (hr : RankStrict ids higher rank) :
    ∃ a, a ∈ maximalIds ids higher := by
  obtain ⟨a, ha, hmin⟩ := exists_min_rank ids rank hne
  refine ⟨a, (maximal_mem_iff ids higher a).mpr ⟨ha, ?_⟩⟩
  intro b hb
  cases hba : higher b a with
  | false => rfl
  | true =>
    have hlt := hr b hb a ha hba
    have hle := hmin b hb
    omega

/-- Bounded positive-length walk on the declared carrier. Fuel n permits
    walks of length at most n. A reported cycle is not inferred from a bad rank. -/
def walk (ids : List Nat) (higher : Rel) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | n+1, a, b => higher a b || ids.any (fun z => higher a z && walk ids higher n z b)

def hasCycle (ids : List Nat) (higher : Rel) : Bool :=
  ids.any fun a => walk ids higher ids.length a a

theorem walk_rank {ids : List Nat} {higher : Rel} {rank : Nat → Nat}
    (hr : RankStrict ids higher rank) {fuel a b : Nat} (ha : a ∈ ids) (hb : b ∈ ids)
    (h : walk ids higher fuel a b = true) : rank a < rank b := by
  induction fuel generalizing a b with
  | zero => simp [walk] at h
  | succ n ih =>
    simp only [walk, Bool.or_eq_true] at h
    rcases h with h | h
    · exact hr a ha b hb h
    · obtain ⟨z, hz, hz'⟩ := List.any_eq_true.mp h
      obtain ⟨haz, hzb⟩ := Bool.and_eq_true_iff.mp hz'
      exact Nat.lt_trans (hr a ha z hz haz) (ih hz hb hzb)

theorem rank_excludes_cycle {ids : List Nat} {higher : Rel} {rank : Nat → Nat}
    (hr : RankStrict ids higher rank) : hasCycle ids higher = false := by
  apply Bool.eq_false_iff.mpr
  intro hc
  obtain ⟨a, ha, hwalk⟩ := List.any_eq_true.mp hc
  exact Nat.lt_irrefl _ (walk_rank hr ha ha hwalk)

/-- Relation edges, not argument attacks or a priority invented by closure. -/
abbrev Pair := Nat × Nat

def relation (edges : List Pair) : Rel := fun a b => decide ((a,b) ∈ edges)

def Structural (ids : List Nat) (edges : List Pair) : Prop :=
  ids.Nodup ∧ edges.Nodup ∧ ∀ e ∈ edges, e.1 ∈ ids ∧ e.2 ∈ ids

instance (ids : List Nat) (edges : List Pair) : Decidable (Structural ids edges) := by
  unfold Structural
  infer_instance

def TransitiveOn (ids : List Nat) (higher : Rel) : Prop :=
  ∀ a ∈ ids, ∀ b ∈ ids, ∀ c ∈ ids, higher a b = true → higher b c = true → higher a c = true

instance (ids : List Nat) (higher : Rel) : Decidable (TransitiveOn ids higher) := by
  unfold TransitiveOn
  infer_instance

inductive Decision where
  | malformed
  | cyclic
  | incomplete
  | outOfScope
  | withheld
  | empty
  | uniqueMaximal (id : Nat)
  | incomparableMaxima (ids : List Nat)
  deriving DecidableEq, Repr

def classify (maxima : List Nat) : Decision :=
  match maxima with
  | [] => .empty
  | [a] => .uniqueMaximal a
  | as => .incomparableMaxima as

theorem classify_unique_iff (xs : List Nat) (a : Nat) :
    classify xs = .uniqueMaximal a ↔ xs = [a] := by
  cases xs with
  | nil => simp [classify]
  | cons h t =>
    cases t <;> simp [classify]

/-- Requires an explicitly transitive relation on the induced carrier, not
    merely a DAG preflight. Nontransitive direct input is not silently closed. -/
def graphDecision (ids : List Nat) (edges : List Pair) (rank : Nat → Nat) : Decision :=
  if Structural ids edges then
    if hasCycle ids (relation edges) then .cyclic
    else if RankStrict ids (relation edges) rank ∧ TransitiveOn ids (relation edges) then
      classify (maximalIds ids (relation edges))
    else .malformed
  else .malformed

theorem graph_unique_exact {ids : List Nat} {edges : List Pair} {rank : Nat → Nat}
    {a : Nat} (h : graphDecision ids edges rank = .uniqueMaximal a) :
    Structural ids edges ∧ RankStrict ids (relation edges) rank ∧
      TransitiveOn ids (relation edges) ∧ maximalIds ids (relation edges) = [a] := by
  by_cases hs : Structural ids edges
  · by_cases hc : hasCycle ids (relation edges) = true
    · simp [graphDecision, hs, hc] at h
    · by_cases hr : RankStrict ids (relation edges) rank ∧ TransitiveOn ids (relation edges)
      · have hh : classify (maximalIds ids (relation edges)) = .uniqueMaximal a := by
          simpa [graphDecision, hs, hc, hr] using h
        exact ⟨hs, hr.1, hr.2, (classify_unique_iff _ _).mp hh⟩
      · simp [graphDecision, hs, hc, hr] at h
  · simp [graphDecision, hs] at h

theorem graph_unique_iff (ids : List Nat) (edges : List Pair) (rank : Nat → Nat)
    (a : Nat) :
    graphDecision ids edges rank = .uniqueMaximal a ↔
      Structural ids edges ∧ RankStrict ids (relation edges) rank ∧
      TransitiveOn ids (relation edges) ∧ maximalIds ids (relation edges) = [a] := by
  constructor
  · exact graph_unique_exact
  · rintro ⟨hs, hr, ht, hm⟩
    have hc := rank_excludes_cycle hr
    simp [graphDecision, hs, hr, ht, hc, hm, classify]

/-- Enumerating the same finite carrier in another order cannot change a
    unique structurally maximal identifier under the same certificate. -/
theorem graph_unique_perm {xs ys : List Nat} (perm : xs.Perm ys)
    (edges : List Pair) (rank : Nat → Nat) (a : Nat)
    (h : graphDecision xs edges rank = .uniqueMaximal a) :
    graphDecision ys edges rank = .uniqueMaximal a := by
  obtain ⟨hs, hr, ht, hm⟩ := graph_unique_exact h
  apply (graph_unique_iff ys edges rank a).mpr
  refine ⟨⟨perm.nodup hs.1, hs.2.1, ?_⟩, ?_, ?_, (unique_maximal_perm perm _ _).mp hm⟩
  · intro e he
    have hb := hs.2.2 e he
    exact ⟨perm.mem_iff.mp hb.1, perm.mem_iff.mp hb.2⟩
  · intro x hx y hy hxy
    exact hr x (perm.mem_iff.mpr hx) y (perm.mem_iff.mpr hy) hxy
  · intro x hx y hy z hz hxy hyz
    exact ht x (perm.mem_iff.mpr hx) y (perm.mem_iff.mpr hy) z (perm.mem_iff.mpr hz) hxy hyz


/-- Full existing IDA scope key includes question ID, code, subject, target,
    context, time, profile, profile version and domain. The source/record is
    retained in the actual upstream premise and not rebuilt from a label. -/
structure Row where
  id : Nat
  rank : Nat
  candidate : Hanbali.Candidate Derivation.Premise
  guard : Hanbali.GuardState

structure Edge where
  higher : Nat
  lower : Nat
  key : Derivation.ScopeKey
  policyVersion : Nat
  source : Judgment.SourceRef
  status : Hanbali.EvidenceStatus

structure Input where
  key : Derivation.ScopeKey
  policyVersion : Nat
  expectedIds : List Nat
  rows : List Row
  edges : List Edge
  coverage : Hanbali.FiniteCoverageReceipt Nat Pair
  scope : Hanbali.ScopeClassificationReceipt

def Input.ids (i : Input) : List Nat := i.rows.map Row.id
def Input.pairs (i : Input) : List Pair := i.edges.map fun e => (e.higher, e.lower)
def Input.rank (i : Input) (a : Nat) : Nat :=
  ((i.rows.find? fun r => r.id == a).map Row.rank).getD 0

def ScopeBound (i : Input) : Prop :=
  Hanbali.verifiedDomain i.scope = some i.key.scope.domain ∧
  (∀ row ∈ i.rows, row.candidate.value.key = i.key) ∧
  ∀ edge ∈ i.edges, edge.key = i.key ∧ edge.policyVersion = i.policyVersion

instance (i : Input) : Decidable (ScopeBound i) := by
  unfold ScopeBound
  infer_instance

/-- Exact agreement with the supplied finite inventory. This cannot prove
    that its supplier captured every relevant historical alternative. -/
def Complete (i : Input) : Prop :=
  Hanbali.verifyCoverage i.coverage = .certified ∧
  i.coverage.declaredRules = i.expectedIds ∧
  i.coverage.declaredExceptions = i.pairs ∧
  i.expectedIds.Nodup ∧
  (∀ a ∈ i.ids, a ∈ i.expectedIds) ∧ (∀ a ∈ i.expectedIds, a ∈ i.ids)

instance (i : Input) : Decidable (Complete i) := by
  unfold Complete
  infer_instance

def rowReady (row : Row) : Bool :=
  Hanbali.candidateAttested row.candidate &&
  decide (row.guard = .satisfied ∧
    row.candidate.source = row.candidate.value.request.record.provenance.source) &&
  match Judgment.decodeRecord row.candidate.value.request.record with
  | none => false
  | some r => match r.payload with
    | .known _ => decide r.WellTyped
    | _ => false

def edgeReady (edge : Edge) : Bool :=
  decide (edge.status = .attested ∧ edge.source.WellFormed)

def EvidenceReady (i : Input) : Prop :=
  i.rows.all rowReady = true ∧ i.edges.all edgeReady = true

instance (i : Input) : Decidable (EvidenceReady i) := by
  unfold EvidenceReady
  infer_instance

/-- Conservative whole-carrier gate: no discarded or unresolved row can
    silently strengthen a competitor. External status labels are assumptions. -/
def decidePriority (i : Input) : Decision :=
  if i.policyVersion = 0 then .malformed
  else if ScopeBound i then
    if Complete i then
      if EvidenceReady i then graphDecision i.ids i.pairs i.rank
      else .withheld
    else .incomplete
  else .outOfScope

structure Report where
  input : Input
  decision : Decision

def report (i : Input) : Report := ⟨i, decidePriority i⟩

theorem report_retains_input (i : Input) : (report i).input = i := rfl

theorem unique_requires_checked_carrier {i : Input} {a : Nat}
    (h : decidePriority i = .uniqueMaximal a) :
    i.policyVersion ≠ 0 ∧ ScopeBound i ∧ Complete i ∧ EvidenceReady i ∧
      Structural i.ids i.pairs ∧ a ∈ maximalIds i.ids (relation i.pairs) ∧
      maximalIds i.ids (relation i.pairs) = [a] := by
  by_cases hp : i.policyVersion = 0
  · simp [decidePriority, hp] at h
  · by_cases hs : ScopeBound i
    · by_cases hc : Complete i
      · by_cases he : EvidenceReady i
        · have hh : graphDecision i.ids i.pairs i.rank = .uniqueMaximal a := by
            simpa [decidePriority, hp, hs, hc, he] using h
          obtain ⟨hg, _, _, hm⟩ := graph_unique_exact hh
          exact ⟨hp, hs, hc, he, hg, by rw [hm]; simp, hm⟩
        · simp [decidePriority, hp, hs, hc, he] at h
      · simp [decidePriority, hp, hs, hc] at h
    · simp [decidePriority, hp, hs] at h

theorem unique_requires_valid_receipts {i : Input} {a : Nat}
    (h : decidePriority i = .uniqueMaximal a) :
    i.coverage.Valid ∧ i.scope.Valid := by
  have checked := unique_requires_checked_carrier h
  constructor
  · exact (Hanbali.verifyCoverage_certified_iff i.coverage).mp checked.2.2.1.1
  · apply (Hanbali.verifiedDomain_ne_none_iff i.scope).mp
    rw [checked.2.1.1]
    simp

theorem incomplete_withheld (i : Input) (hc : ¬ Complete i) (a : Nat) :
    decidePriority i ≠ .uniqueMaximal a := by
  intro h
  exact hc (unique_requires_checked_carrier h).2.2.1

theorem out_of_scope_withheld (i : Input) (hs : ¬ ScopeBound i) (a : Nat) :
    decidePriority i ≠ .uniqueMaximal a := by
  intro h
  exact hs (unique_requires_checked_carrier h).2.1

theorem evidence_withheld (i : Input) (he : ¬ EvidenceReady i) (a : Nat) :
    decidePriority i ≠ .uniqueMaximal a := by
  intro h
  exact he (unique_requires_checked_carrier h).2.2.2.1

#print axioms maximal_mem_iff
#print axioms maximal_incomparable
#print axioms maximal_perm
#print axioms unique_maximal_perm
#print axioms exists_min_rank
#print axioms maximal_exists_of_rank
#print axioms walk_rank
#print axioms rank_excludes_cycle
#print axioms classify_unique_iff
#print axioms graph_unique_exact
#print axioms graph_unique_iff
#print axioms graph_unique_perm
#print axioms report_retains_input
#print axioms unique_requires_checked_carrier
#print axioms unique_requires_valid_receipts
#print axioms incomplete_withheld
#print axioms out_of_scope_withheld
#print axioms evidence_withheld

end Hanbali.LegalInference
