module

public import OAI.NumberTheory.Transcendence.FilteredFrobenius.WeakAdmissibility
public import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The number of a filtered subspace

We use ordinary finite-dimensional filtered linear algebra:
the sum is finite and can be written also as a weighted sum of
dimensions (summation by parts), or as a sum of weights along
an adapted basis. We isolate supermodularity, needed in passing
from native weak admissibility to bounds on geometric subspaces.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.FilteredFrobenius

open Module Finset

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {F : ℤ → Submodule K V}


def hdim (U : Submodule K V) : ℤ := Module.finrank K U

@[simp] lemma hdim_top : hdim (⊤ : Submodule K V) = Module.finrank K V := by simp [hdim]

@[simp] lemma hdim_bot : hdim (⊥ : Submodule K V) = 0 := by simp [hdim]

section
variable [FiniteDimensional K V]

lemma hdim_mono {U W : Submodule K V} (h : U ≤ W) : hdim U ≤ hdim W :=
  Int.ofNat_le.mpr (Submodule.finrank_mono h)

lemma hdim_modular (U W : Submodule K V) :
    hdim (U ⊔ W) + hdim (U ⊓ W) = hdim U + hdim W := by
  simp only [hdim, ← Int.natCast_add, Submodule.finrank_sup_add_finrank_inf_eq]

end

lemma hodgeNumber_bot (F : ℤ → Submodule K V) : hodgeNumber F ⊥ = 0 := by
  change ∑ᶠ i : ℤ, i * (hdim (⊥ ⊓ F i) - hdim (⊥ ⊓ F (i+1))) = 0
  simp

namespace FiniteFiltration

variable {a b i : ℤ}

lemma le_low (h : FiniteFiltration F) (ha : F a = ⊤) (hi : i ≤ a) : F i = ⊤ :=
  top_unique (ha ▸ h.anti hi)

lemma high_le (h : FiniteFiltration F) (hb : F b = ⊥) (hi : b ≤ i) : F i = ⊥ :=
  bot_unique (hb ▸ h.anti hi)

lemma bounds_at (h : FiniteFiltration F) (m : ℤ) :
    ∃ a b, F a = ⊤ ∧ F b = ⊥ ∧ a ≤ m ∧ m ≤ b := by
  obtain ⟨a,ha⟩ := h.low
  obtain ⟨b,hb⟩ := h.high
  exact ⟨min a m, max b m, h.le_low ha (min_le_left ..), h.high_le hb (le_max_left ..),
    min_le_right .., le_max_right ..⟩

lemma bounds (h : FiniteFiltration F) :
    ∃ a b, F a = ⊤ ∧ F b = ⊥ ∧ a ≤ b := by
  obtain ⟨a,b,ha,hb,h₁,h₂⟩ := h.bounds_at 0
  exact ⟨a,b,ha,hb,h₁.trans h₂⟩

lemma finite_sum (h : FiniteFiltration F) (ha : F a = ⊤) (hb : F b = ⊥)
    (U : Submodule K V) :
    hodgeNumber F U = ∑ i ∈ Ico a b, i * (hdim (U ⊓ F i) - hdim (U ⊓ F (i+1))) := by
  apply finsum_eq_sum_of_support_subset
  intro i hi
  change i * (_ - _) ≠ 0 at hi
  apply mem_Ico.mpr
  constructor
  · by_contra! e
    rw [h.le_low ha e.le, h.le_low ha e, sub_self, mul_zero] at hi
    contradiction
  · by_contra! e
    rw [h.high_le hb e, h.high_le hb (by omega : b ≤ i+1), sub_self, mul_zero] at hi
    contradiction

private lemma byParts (d : ℤ → ℤ) (hab : a ≤ b) :
    ∑ i ∈ Ico a b, i * (d i - d (i+1)) =
      a * d a + ∑ i ∈ Ico a b, d (i+1) - b * d b := by
  induction b,hab using Int.leInduction with
  | base => simp
  | succ b hab ih =>
    rw [show Ico a (b+1) = Icc a b by ext; simp; omega, ← Ico_insert_right hab, sum_insert (by simp),
      sum_insert (by simp), ih]
    ring

lemma formula (h : FiniteFiltration F) (ha : F a = ⊤) (hb : F b = ⊥) (hab : a ≤ b)
    (U : Submodule K V) :
    hodgeNumber F U = a * hdim U + ∑ i ∈ Ico a b, hdim (U ⊓ F (i+1)) := by
  rw [h.finite_sum ha hb, byParts (fun i => hdim (U ⊓ F i)) hab, ha, hb]
  simp

variable [FiniteDimensional K V]

lemma supermodular (h : FiniteFiltration F) (U W : Submodule K V) :
    hodgeNumber F U + hodgeNumber F W ≤
    hodgeNumber F (U ⊔ W) + hodgeNumber F (U ⊓ W) := by
  obtain ⟨a,b,ha,hb,hab⟩ := h.bounds
  simp only [h.formula ha hb hab]
  rw [add_add_add_comm, add_add_add_comm (a * hdim (U ⊔ W)), ← mul_add, ← mul_add,
      hdim_modular, add_le_add_iff_left, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← hdim_modular, inf_inf_inf_comm, inf_idem, add_le_add_iff_right]
  exact hdim_mono (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right))


lemma quotient_bound (h : FiniteFiltration F) (U : Submodule K V)
    (m : ℤ) (hm : F (m+1) ≤ U) :
    hodgeNumber F ⊤ - hodgeNumber F U ≤ m * (hdim (⊤ : Submodule K V) - hdim U) := by
  obtain ⟨a,b,ha,hb,ham,hmb⟩ := h.bounds_at m
  set c := hdim (⊤ : Submodule K V) - hdim U
  have lt : ∀ i, hdim (F i) - hdim (U ⊓ F i) ≤ c := by
    intro i
    have := hdim_mono (le_top (a := U ⊔ F i))
    have := hdim_modular U (F i)
    omega
  simp only [h.formula ha hb (ham.trans hmb), top_inf_eq]
  rw [add_sub_add_comm, ← mul_sub, ← sum_sub_distrib]
  have cut : ∑ i ∈ Ico a b, (hdim (F (i+1)) - hdim (U ⊓ F (i+1))) ≤ (m-a) * c := by
    rw [← sum_subset (Ico_subset_Ico le_rfl hmb)]
    · simpa [Int.card_Ico,max_eq_left (sub_nonneg_of_le ham)] using
        (sum_le_sum (s := Ico a m) (fun i _ => lt (i+1)))
    · intro i hab e
      rw [mem_Ico] at *
      rw [inf_eq_right.mpr ((h.anti (by omega)).trans hm), sub_self]
  exact (add_le_add le_rfl cut).trans_eq (by rw [← add_mul]; congr 1; omega)


end FiniteFiltration

variable {ι : Type*}

structure Adapted (F : ℤ → Submodule K V) (b : Basis ι K V) (w : ι → ℤ) : Prop where
  mem (j) : b j ∈ F (w j)
  coord (i : ℤ) (x) (hx : x ∈ F i) (j) (hj : w j < i) : b.repr x j = 0

variable [Fintype ι]

lemma FiniteFiltration.adapted [FiniteDimensional K V] (h : FiniteFiltration F) (b₀ : Basis ι K V) :
    ∃ (b : Basis ι K V) (w : ι → ℤ), Adapted F b w := by
  classical
  obtain ⟨lo,hlo⟩ := h.low
  obtain ⟨hi,hhi⟩ := h.high
  let P (z : ℤ) := ∃ (b : Basis ι K V) (w : ι → ℤ),
    (∀ j, b j ∈ F (w j)) ∧ z = ∑ j, w j
  have bound : ∃ t, ∀ z, P z → z ≤ t := by
    use ∑ _ : ι, hi
    rintro _ ⟨b,w,hm,rfl⟩
    apply sum_le_sum; intro j _
    by_contra! e
    specialize hm j
    rw [h.high_le hhi e.le] at hm
    exact b.ne_zero j hm
  obtain ⟨_, ⟨b,w,hm,rfl⟩,max⟩ := Int.exists_greatest_of_bdd bound
    ⟨_, b₀, fun _ => lo, by simp [hlo], rfl⟩
  refine ⟨b,w,hm,?_⟩
  intro i x hx j hj
  by_contra hne
  -- Then x could have replaced b j.
  have hl := b.linearIndependent.update j x ⟨1, one_mem _, b.repr x,
    mem_nonZeroDivisors_of_ne_zero hne, by rw [one_smul, b.linearCombination_repr]⟩
  have hs := hl.span_eq_top_of_card_eq_finrank' (Module.finrank_eq_card_basis b).symm
  have le : ∑ k, Function.update w j i k ≤ ∑ k, w k := by
    refine max _ ⟨Basis.mk hl hs.ge, _, ?_, rfl⟩
    intro k
    rw [Basis.coe_mk]
    by_cases hk : k = j
    · simpa [hk]
    · simpa [hk] using hm k
  refine not_lt_of_ge le (sum_lt_sum ?_ ⟨j, mem_univ j, by simpa⟩)
  intro k _
  by_cases hk : k = j
  · simpa [hk] using hj.le
  · simp [hk]

lemma Adapted.span {b : Basis ι K V} {w : ι → ℤ}
    (ha : Adapted F b w) (h : FiniteFiltration F) (i) :
    F i = Submodule.span K (Set.range fun j : {j // i ≤ w j} => b j) := by
  apply le_antisymm
  · intro x hx
    rw [← b.sum_repr x]
    apply Submodule.sum_mem
    intro j _
    by_cases hj : i ≤ w j
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩)
    · rw [ha.coord i x hx j (not_le.mp hj), zero_smul]
      exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    exact h.anti j.property (ha.mem _)


lemma Adapted.number {b : Basis ι K V} {w : ι → ℤ}
    (ha : Adapted F b w) (h : FiniteFiltration F) :
    hodgeNumber F ⊤ = ∑ j, w j := by
  obtain ⟨l,r,hl,hr,-⟩ := h.bounds
  have hw (j) : w j ∈ Ico l r := by
    apply mem_Ico.mpr
    constructor
    · by_contra! hj
      have := ha.coord l (b j) (by simp [hl]) j hj
      simp at this
    · by_contra! hj
      have := ha.mem j
      rw [h.high_le hr hj] at this
      exact b.ne_zero j this
  have dim (i) : hdim (F i) = ∑ j, if i ≤ w j then 1 else 0 := by
    rw [ha.span h, hdim,
      finrank_span_eq_card (show LinearIndependent K (fun j : {j // i ≤ w j} => b j) from
        b.linearIndependent.comp _ Subtype.val_injective)]
    simp [Fintype.card_subtype]
  rw [h.finite_sum hl hr]
  simp only [top_inf_eq,dim, ← sum_sub_distrib, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_eq_single_of_mem (w j) (hw j)]
  · simp
  · intro i _ hij
    simp [show i ≤ w j ↔ i+1 ≤ w j by omega]


lemma FiniteFiltration.columns [FiniteDimensional K V] (h : FiniteFiltration F)
    (U : Submodule K V) (b₀ : Basis ι K U) :
    ∃ (b : Basis ι K U) (w : ι → ℤ),
      (∀ j, (b j : V) ∈ F (w j)) ∧ hodgeNumber F U = ∑ j, w j := by
  let E (i) := (F i).comap U.subtype
  have he : FiniteFiltration E := by
    obtain ⟨l,r,hl,hr,-⟩ := h.bounds
    exact ⟨fun _ _ hij => Submodule.comap_mono (h.anti hij),
      ⟨r, by simp [E,hr]⟩, ⟨l, by simp [E,hl]⟩⟩
  obtain ⟨b,w,ha⟩ := he.adapted b₀
  refine ⟨b,w,ha.mem,?_⟩
  have e (i) : hdim (U ⊓ F i) = hdim (⊤ ⊓ E i) := by
    rw [top_inf_eq, show U ⊓ F i = (E i).map U.subtype by simp [E]]
    rw [hdim, hdim, Submodule.finrank_map_subtype_eq]
  rw [← ha.number he]
  unfold hodgeNumber
  simp only [hdim] at e
  simp_rw [e]

end OAI.NumberTheory.Transcendence.FilteredFrobenius
