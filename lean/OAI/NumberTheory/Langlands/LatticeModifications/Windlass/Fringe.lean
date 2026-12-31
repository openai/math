module

public import OAI.NumberTheory.Langlands.LatticeModifications.Windlass.Splice
public import Mathlib.Data.Set.PowersetCard

/-!
# Exterior read

Take the wedge on the entire nonnegative-span part. In its
degree, this is the unique largest span. Under a crossing
condition, this read also has positive torque.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Windlass

abbrev Blade (I : Type) (k : ℕ) := ↥(Set.powersetCard I k)

variable {n : ℕ} {E I : Type}

def teeth (w : Weights n E I) (k : ℕ) : Weights n E (Blade I k) :=
  fun blade e j => ∑ i ∈ blade.val, w i e j

open Set.powersetCard in
def turnBlade (σ : Equiv.Perm I) (k : ℕ) : Equiv.Perm (Blade I k) where
  toFun := map k σ.toEmbedding
  invFun := map k σ.symm.toEmbedding
  left_inv b := by apply Subtype.ext; ext; simp
  right_inv b := by apply Subtype.ext; ext; simp

lemma Balanced.teeth {w : Weights n E I} (h : Balanced w) (k : ℕ) :
    Balanced (teeth w k) := by
  intro e f σ
  obtain ⟨τ, ht⟩ := h e f σ
  refine ⟨turnBlade τ k, fun b j => ?_⟩
  change (∑ i ∈ b.val.map τ.toEmbedding, w i f j) = _
  rw [Finset.sum_map]
  simp_rw [Equiv.coe_toEmbedding, ht]
  rfl

abbrev Teeth (I : Type) [Fintype I] := Fin (Fintype.card I + 1)

namespace Stroke

variable (s : Stroke n E) (w : Weights n E I)

lemma blade_span {k : ℕ} (b : Blade I k) :
    s.span (teeth w k) b = ∑ i ∈ b.val, s.span w i := by
  simp [span, teeth, Finset.mul_sum]

lemma blade_torque {k : ℕ} (b : Blade I k) :
    s.torque (teeth w k) b = ∑ i ∈ b.val, s.torque w i := by
  simp [torque, teeth, Finset.sum_sub_distrib]

variable [Fintype I]

def fringe : Finset I :=
  Finset.univ.filter fun i => 0 ≤ s.span w i

lemma mem_fringe (i : I) : i ∈ s.fringe w ↔ 0 ≤ s.span w i := by
  simp [fringe]

def tip : Teeth I :=
  ⟨(s.fringe w).card, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩

def crest : Blade I (s.tip w) :=
  Set.powersetCard.ofCard (s := s.fringe w) rfl

lemma crest_max (b : Blade I (s.tip w)) (hne : b ≠ s.crest w) :
    s.span (teeth w _) b < s.span (teeth w _) (s.crest w) := by
  classical
  rw [s.blade_span, s.blade_span]
  obtain ⟨i, hi, hi'⟩ := (Set.powersetCard.exists_mem_notMem_iff_ne ..).mp hne
  change i ∈ b.val at hi
  change i ∉ s.fringe w at hi'
  rw [s.mem_fringe] at hi'
  change _ < ∑ i ∈ (Finset.univ.filter fun i => 0 ≤ s.span w i), s.span w i
  have hfilter : (Finset.univ.filter fun j => j ∈ b.val) = b.val := by ext; simp
  rw [← hfilter, Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_lt_sum
  · intro j _; split_ifs <;> omega
  · exact ⟨i, Finset.mem_univ _, by rw [ite_eq_left hi, ite_eq_right hi']; omega⟩

lemma crest_positive (hw : Balanced w)
    (h : ∃ i, 0 ≤ s.span w i ∧ s.span w i < s.torque w i) :
    0 < s.torque (teeth w _) (s.crest w) := by
  obtain ⟨τ, ht⟩ := s.paired hw
  let f (i : I) := if 0 ≤ s.span w i then s.torque w i else 0
  rw [s.blade_torque]
  change 0 < ∑ i ∈ s.fringe w, s.torque w i
  rw [fringe, Finset.sum_filter]
  change 0 < ∑ i, f i
  suffices 0 < ∑ i, (f i + f (τ i)) by
    rw [Finset.sum_add_distrib, Equiv.sum_comp] at this; omega
  apply Finset.sum_pos'
  · intro i _
    have := ht i
    dsimp only [f]; split_ifs <;> omega
  · obtain ⟨i, _⟩ := h
    refine ⟨i, Finset.mem_univ _, ?_⟩
    have := ht i
    dsimp only [f]; split_ifs <;> omega

lemma crest_live {O : Type} [CommRing O] [DecidableEq I] [DecidableEq E]
    (L : Reel (teeth w (s.tip w)) O)
    (hw : Balanced w) (h : ∃ i, 0 ≤ s.span w i ∧ s.span w i < s.torque w i) :
    L.Live s (s.crest w) where
  positive := s.crest_positive w hw h
  holds C f := (L.beam C f).holds_of_max s (s.crest_max w)

end Stroke

end OAI.NumberTheory.Langlands.LatticeModifications.Windlass
