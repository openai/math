module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Stock
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkBase
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore

/-!
Two small positive steps to a common word. Given X with a regular marker
and principal C, we can place a reserve marker immediately before its marker,
and supplement it with a little width. This increment Y fits on X, and
an extended increment fits on C producing the same word; in each increment
the reserve marker is last.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT
open Supply Filter
open scoped Topology Ac

namespace Flue

section
variable {M : Marker} {K : Kit} {F : Face} {B : Tokens}

private lemma high (reg : M.word.Regular) {i} (h : i ∈ M.slots) : M.low = false := by
  cases e : M.low
  · rfl
  · exact False.elim (reg _ (M.token_mem h) (M.name i) (by simp [Marker.token, e]))

lemma reserve_before (K : Kit) (reg : M.word.Regular) :
    K.Before (M.reserve 0).word M.word := by
  intro a ha b hb
  obtain ⟨i, _, rfl⟩ := Marker.mem_word.mp ha
  obtain ⟨j, hj, rfl⟩ := Marker.mem_word.mp hb
  simp [Marker.token, Marker.reserve, Kit.score, high reg hj, Prod.Lex.toLex_lt_toLex]

lemma before_reserve (reg : M.word.Regular) (r : B.Regular)
    (e : K.Before B M.word) : K.Before B (M.reserve 0).word := by
  intro a ha b hb
  obtain ⟨j, hj, rfl⟩ := Marker.mem_word.mp hb
  change j ∈ M.slots at hj
  specialize e a ha _ (M.token_mem hj)
  specialize r a ha
  simp [Kit.score, Marker.reserve, Marker.token, high reg hj, Prod.Lex.toLex_lt_toLex] at e ⊢
  rcases e with h|⟨p, q⟩
  · exact .inl h
  refine .inr ⟨p, ?_⟩
  split
  · rename_i h
    exact False.elim (r _ h)
  · rename_i h
    simp [h] at q
  · decide

lemma reserve_fits (p : M.word.Fits F) :
    ((M.reserve 0).word).Fits F := by
  constructor
  · intro a ha
    obtain ⟨_, hi, rfl⟩ := Marker.mem_word.mp ha
    exact p.1 (M.token _) (M.token_mem hi)
  · intro a ha k l e
    obtain ⟨_, hi, rfl⟩ := Marker.mem_word.mp ha
    cases e
    exact p.2 (M.token _) (M.token_mem hi) _ _ rfl

lemma reserve_valid (p : M.word ⊆ K.tokens) (reg : M.word.Regular)
    (law : K.LowMarks) (pos : ∀ a ∈ K.tokens, 1 ≤ a.addr.n) :
    (M.reserve 0).word ⊆ K.tokens := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := Marker.mem_word.mp ha
  have e := p (M.token_mem hi)
  apply law (i := M.idx)
  · simpa [Marker.reserve, Marker.token, high reg hi] using e
  · exact pos _ e

lemma reserve_fresh (M : Marker) (r : B.Regular) :
    Disjoint B (M.reserve 0).word := by
  refine Finset.disjoint_left.mpr fun a e h => ?_
  obtain ⟨i, _, rfl⟩ := Marker.mem_word.mp h
  exact r _ e _ rfl

end

variable {I : Type} {s : Station I} {z : Qty}

variable {A C : I → Tokens} {m : I → Marker} {x : Qty}

/-- Dyed and of exact width. -/
structure Fuel (s : Station I) (x : Qty) (A : I → Tokens) (m : I → Marker) : Prop where
  white : s.F.White x
  allowed : Allowed s.U s.K s.F A
  size : ∀ᶠ i in s.U.f, (A i).width = x
  marked : ∀ᶠ i in s.U.f, (s.K i).Marked (A i) (m i) ∧ (m i).slots = s.F.slots
  gate : ∀ᶠ i in s.U.f, s.Gate (m i)
  spare : RoleSpare s.U A

lemma Fuel.mark (f : Fuel s x A m) (a : s.Adjusted) : Mark s x A m where
  white := f.white
  width := Near.from_approach
    ⟨f.white.supports, f.size.mono fun _ h => h ▸ f.white.supports,
      f.size.mono fun _ h => h.ge, tendsto_const_nhds.congr' (f.size.mono fun _ h => h.symm)⟩ a.pad
  allowed := f.allowed
  marked := f.marked
  gate := f.gate
  trim := a.trim _ f.spare

abbrev ember (m : I → Marker) := fun i => (m i).reserve 0

theorem filler (a : s.Adjusted) (b : Mark s z A m)
    (sp : RoleSpare s.U A) (r : ∀ᶠ i in s.U.f, (A i).Regular)
    (t : s.F.White x) :
    ∃ Y, Fuel s x Y (ember m) ∧ Fits s A m Y := by
  let Z := fun i => ((ember m) i).word
  have u : ∀ᶠ i in s.U.f, (m i).word ⊆ (A i) := b.marked.mono fun _ h => h.1.subset
  have reg := (r.and u).mono fun _ j => j.1.mono j.2
  have spareZ : RoleSpare s.U Z :=
    sp.via_addr (by
      filter_upwards [u] with i le t h
      obtain ⟨_, j, rfl⟩ := Marker.mem_word.mp h
      exact ⟨_, le (Marker.token_mem j), rfl⟩)
  have valid : ∀ᶠ i in s.U.f, (m i).word ⊆ (s.K i).tokens :=
    (u.and b.allowed.valid).mono fun _ j => j.1.trans j.2
  have z : Allowed s.U s.K s.F Z := by
    constructor
    · filter_upwards [valid, reg, a.stock.lowMarks, a.stock.inflating 1] with i
      exact reserve_valid
    · filter_upwards [u, b.allowed.fits] with _ l f
      exact reserve_fits (f.mono l)
  obtain ⟨B, sB, w, q⟩ := a.refills x t.supports t.nonneg A sp
  have before : ∀ᶠ i in s.U.f, (s.K i).Before (B i) (Z i) := by
    filter_upwards [q, b.marked, z.valid, b.gate] with i p h v g
    exact p.2 (ember m i) h.2 v g
  refine ⟨_, ⟨t, w.allowed.union z, ?_, ?_, b.gate, sB.union spareZ⟩, ?_, ?_⟩
  · filter_upwards [before, w.width] with i e v
    rw [Tokens.width_union e.disjoint, v, show (Z i).width = 0 from Marker.width _, add_zero]
  · filter_upwards [before, b.marked] with i e j
    exact ⟨e.marked, j.2⟩
  · filter_upwards [q, r] with i p e
    exact Finset.disjoint_union_right.mpr ⟨p.1, reserve_fresh _ e⟩
  · filter_upwards [q, reg, b.marked, valid, b.gate] with i p r e u g
    exact (p.2 _ e.2 u g).union_left (reserve_before _ r)

/-- One side of the amendment. -/
def Step (s : Station I) (A : I → Tokens) (m : I → Marker)
    (y : Qty) (Y : I → Tokens) : Prop :=
  Fuel s y Y (ember m) ∧ Fits s A m Y

theorem amend (a : s.Adjusted) (b : Mark s z A m)
    (sp : RoleSpare s.U A) (r : ∀ᶠ i in s.U.f, (A i).Regular)
    (sub : ∀ i, C i ⊆ A i) (p : ∀ᶠ i in s.U.f, Principal (A i) (C i)) (t : s.F.White x) :
    ∃ Y Z, Step s A m x Y ∧ Step s C m x Z ∧
      ∀ i, A i ∪ Y i = C i ∪ Z i := by
  obtain ⟨Y, f, g⟩ := filler a b sp r t
  let R := fun i => A i \ C i
  have u : ∀ᶠ i in s.U.f, R i ⊆ A i := .of_forall fun _ => Finset.sdiff_subset
  have before : ∀ᶠ i in s.U.f, (s.K i).Before (R i) (m i).word := by
    filter_upwards [b.marked, p] with i e h
    exact e.1.before.mono (Finset.sdiff_subset_sdiff (by rfl) (principal_marker h e.1.subset)) (by rfl)
  have br : ∀ᶠ i in s.U.f, (s.K i).Before (R i) (ember m i).word := by
    filter_upwards [b.marked, r, u, before] with i e r h d
    exact before_reserve (r.mono e.1.subset) (r.mono h) d
  refine ⟨Y, fun i => Y i ∪ R i, ⟨f, g⟩,
    ⟨⟨t, f.allowed.union (b.allowed.mono u), ?_, ?_, f.gate, f.spare.union (sp.mono u)⟩, ?_, ?_⟩, ?_⟩
  · filter_upwards [p, g.disj, u, f.size] with i h e le size
    rw [Tokens.width_union (e.symm.mono_right le), Tokens.width_sdiff h.subset, h.width, sub_self,
      add_zero, size]
  · filter_upwards [br, f.marked] with i e h
    exact ⟨h.1.union e, h.2⟩
  · filter_upwards [g.disj, p] with i e h
    exact Finset.disjoint_union_right.mpr ⟨e.mono_left h.subset, Finset.disjoint_sdiff⟩
  · filter_upwards [g.before, before] with _ e h
    exact e.union_left h
  · intro i
    dsimp only
    rw [Finset.union_comm (Y i), ← Finset.union_assoc, Finset.union_sdiff_of_subset (sub i)]

end Flue
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
