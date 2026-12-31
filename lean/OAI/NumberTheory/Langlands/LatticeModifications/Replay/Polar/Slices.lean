module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import OAI.NumberTheory.Langlands.Recording.Code
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Buckets and their slices -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay.Polar

variable {J B : Type} [LinearOrder B] (p : J → B)

def pre (b : B) : Set J := {j | p j < b}
def upto (b : B) : Set J := {j | p j ≤ b}

lemma pre_sub (b : B) : pre p b ⊆ upto p b := fun _ h => le_of_lt h

def slice (b : B) (d : J → Bool) (c : Bool) : Set J :=
  {j | p j < b ∨ p j = b ∧ d j = c}

variable (b : B) (d : J → Bool) (c : Bool)

lemma slice_lo : pre p b ⊆ slice p b d c := fun _ h => .inl h
lemma slice_hi : slice p b d c ⊆ upto p b :=
  fun _ h => h.elim le_of_lt (fun h => le_of_eq h.1)

lemma slice_union : slice p b d false ∪ slice p b d true = upto p b := by
  refine Set.Subset.antisymm (Set.union_subset (slice_hi ..) (slice_hi ..)) ?_
  intro j h
  rcases lt_or_eq_of_le h with hj|hj
  · exact .inl (.inl hj)
  · cases hd : d j
    · exact .inl (.inr ⟨hj,hd⟩)
    · exact .inr (.inr ⟨hj,hd⟩)

lemma slice_inter : slice p b d false ∩ slice p b d true = pre p b := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter (slice_lo ..) (slice_lo ..))
  rintro j ⟨h,k⟩
  rcases h with h|⟨-,h⟩
  · exact h
  · rcases k with k|⟨-,k⟩
    · exact k
    · simp [h] at k

/-- Failure of additivity between slices of opposite signs. -/
def gap (p : J → B) (y : Set J → ℝ) (d : J → Bool) (b : B) : ℝ :=
  y (upto p b) + y (pre p b) - y (slice p b d false) - y (slice p b d true)

variable [Fintype B]

lemma lower_chain (P : Finset B → Prop) (hempty : P ∅)
    (hstep : ∀ (s : Finset B) (b : B), (∀ a, a ∈ s ↔ a < b) → P s → P (insert b s)) :
    P Finset.univ := by
  suffices h : ∀ s, (∀ a b, a < b → b ∈ s → a ∈ s) → P s from h _ (by simp)
  intro s
  induction s using Finset.induction_on_max with
  | empty => exact fun _ => hempty
  | insert b s h ih =>
    intro hs
    have he : ∀ a, a ∈ s ↔ a < b :=
      fun a => ⟨h a, fun ha =>
        (Finset.mem_insert.mp (hs a b ha (Finset.mem_insert_self ..))).resolve_left ha.ne⟩
    exact hstep s b he (ih fun a c lt m => (he a).mpr (lt.trans (h _ m)))

omit [Fintype B] in
lemma lower_pre (s : Finset B) (hs : ∀ a, a ∈ s ↔ a < b) : p ⁻¹' ↑s = pre p b :=
  Set.ext fun j => hs (p j)

omit [Fintype B] in
lemma lower_upto (s : Finset B) (hs : ∀ a, a ∈ s ↔ a < b) :
    p ⁻¹' ↑(insert b s) = upto p b := by
  ext j; simp [hs, upto, le_iff_eq_or_lt]

lemma telescopes (y : Set J → ℝ) :
    ∑ b, (y (upto p b) - y (pre p b)) = y Set.univ - y ∅ := by
  let P (s : Finset B) :=
    ∑ b ∈ s, (y (upto p b) - y (pre p b)) = y (p ⁻¹' ↑s) - y ∅
  suffices P Finset.univ by simpa [P]
  refine lower_chain P (by simp [P]) ?_
  unfold P
  intro s b hs ih
  rw [Finset.sum_insert (by simp [hs]), ih, lower_pre p b s hs, lower_upto p b s hs]
  exact sub_add_sub_cancel ..

end OAI.NumberTheory.Langlands.LatticeModifications.Replay.Polar

end
end

/-! # Short sums of code signs mask arbitrary bucket sets -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay.Polar
open Recording

variable {J B : Type} {H : Set (J → Bool)}

def refineBy (p : J → B) (d : J → Bool) (c : Bool) (j : J) : B ×ₗ Bool :=
  toLex (p j, d j ^^ c)

def coef {K : Type} [Fintype K] (f : K → J → Bool) (j : J) : ℤ :=
  ∑ k, zsign (f k j)

lemma coef_xor {K : Type} [Fintype K] (f : K → J → Bool) (d : J → Bool) (j : J) :
    coef (fun k x => f k x ^^ d x) j = coef f j * zsign (d j) := by
  simp [coef, Finset.sum_mul]

def Masks (p : J → B) (H : Set (J → Bool)) (n : ℕ) : Prop :=
  ∀ s : Set B, ∃ (K : Type) (_ : Fintype K) (f : K → J → Bool),
    Fintype.card K ≤ n ∧ (∀ k, f k ∈ H) ∧ (∀ j, coef f j = 0 ↔ p j ∈ s)

lemma Masks.mono {p : J → B} {n n' : ℕ} (h : Masks p H n) (hn : n ≤ n') : Masks p H n' := by
  intro s; obtain ⟨K,i,f,hK,hf⟩ := h s; exact ⟨K,i,f,hK.trans hn,hf⟩

lemma masks_unit (h : IsCode H) : Masks (fun _ => ()) H 1 := by
  intro s
  by_cases hs : () ∈ s
  · exact ⟨Empty, inferInstance, Empty.elim, by simp, by simp, by simp [coef, hs]⟩
  · exact ⟨Unit, inferInstance, fun _ _ => false, by simp, fun _ => h.zero, by simp [coef, hs]⟩

lemma Masks.step {p : J → B} {n : ℕ} (h : Masks p H n)
    (hc : IsCode H) (ht : (fun _ => true) ∈ H) {d} (hd : d ∈ H) (c : Bool) :
    Masks (refineBy p d c) H (n * 4) := by
  intro s
  obtain ⟨K,_,f,hK,hf,hf'⟩ := h {b | toLex (b,false) ∈ s}
  obtain ⟨L,_,g,hL,hg,hg'⟩ := h {b | toLex (b,true) ∈ s}
  let D j := d j ^^ c
  have hD : D ∈ H := hc.xor_mem _ hd _ (by cases c; exact hc.zero; exact ht)
  let D' j := D j ^^ true
  refine ⟨_, inferInstance, Sum.elim (Sum.elim f fun k j => f k j ^^ D j)
    (Sum.elim g fun k j => g k j ^^ D' j), by simp; omega, ?_, ?_⟩
  · rintro ((k|k)|k|k)
    · exact hf k
    · exact hc.xor_mem _ (hf k) _ hD
    · exact hg k
    · exact hc.xor_mem _ (hg k) _ (hc.xor_mem _ hD _ ht)
  · intro j
    simp only [coef, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    simp only [zsign_xor, ← Finset.sum_mul]
    change coef f j + coef f j * zsign (D j) +
        (coef g j + coef g j * zsign (D j ^^ true)) = 0 ↔ toLex (p j, D j) ∈ s
    cases D j
    · refine Iff.trans ?_ (hf' j)
      simp; omega
    · refine Iff.trans ?_ (hg' j)
      simp; omega

end OAI.NumberTheory.Langlands.LatticeModifications.Replay.Polar
