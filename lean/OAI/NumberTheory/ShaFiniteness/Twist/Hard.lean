module

public import OAI.NumberTheory.ShaFiniteness.Twist.Field
public import Mathlib.GroupTheory.CosetCover

/-!
# Large orbits allow moving finite sets apart
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Twist
open OAI.NumberTheory.RankCircuits.EC Module
open scoped Pointwise

variable {E : Geo} {T : Twist E} {r : ℝ}

lemma Hard.le_finrank (h : T.Hard r) {K : Amb} [NumberField K] {P : Pt} (hp : T.Defined K P) :
    r ≤ finrank ℚ K := by
  have hf := T.finite_orbit ⊥ hp.algebraic
  apply (h P hf.toFinset (fun g => hf.mem_toFinset.mpr
    (T.mem_orbit.mpr ⟨g,fixes_bot _,rfl⟩))).trans
  rw [Nat.cast_le, ← Set.ncard_coe_finset, hf.coe_toFinset, ncard_orbit,
    fixer_bot, Subgroup.relIndex_top_right]
  exact Nat.le_of_dvd finrank_pos (index_fixer K ▸
    Subgroup.index_dvd_of_le (defined_iff_le.mp hp))

lemma Hard.of_orbit (h : T.Hard r) (K : Amb) [NumberField K] {P : Pt}
    (hp : (T.orbit K P).Finite) :
    r ≤ (T.orbit K P).ncard * (finrank ℚ K : ℝ) := by
  have ha : P ∈ Algebraic E :=
    T.algebraic_of_finite_orbit hp fun g hg =>
      T.mem_orbit.mpr ⟨g,hg.mono (le_alg K),rfl⟩
  have := T.numberField_field K ha
  rw [← Nat.cast_mul, ← T.finrank_field _ ha]
  exact h.le_finrank (T.defined_field K ha)

/-- Move two sets apart, while fixing a field. -/
lemma Hard.disjoint (h : T.Hard r) (K : Amb) [NumberField K] (A B : Finset Pt)
    (hcard : (A.card : ℝ) * B.card * finrank ℚ K < r) :
    ∃ g : AutC, Fixes g K ∧ ∀ x ∈ A, T.twist g x ∉ B := by
  by_contra! bad
  let b (i : Pt × Pt) : fixer K := Classical.epsilon fun g => T.twist g i.1 = i.2
  let H (i : Pt × Pt) := (T.stabilizer i.1).subgroupOf (fixer K)
  have cover : ⋃ i ∈ A ×ˢ B, b i • (H i : Set (fixer K)) = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro g
    obtain ⟨x,hx,hy⟩ := bad g g.property
    let i := (x, T.twist g x)
    apply Set.mem_iUnion₂.mpr
    refine ⟨i, Finset.mem_product.mpr ⟨hx,hy⟩, (mem_leftCoset_iff ..).mpr ?_⟩
    exact T.inv_mul_mem_stabilizer.mpr
      (show T.twist (b i) i.1 = i.2 from Classical.epsilon_spec
        (show ∃ τ : fixer K, T.twist τ i.1 = i.2 from ⟨g,rfl⟩))
  obtain ⟨i,_,hfin,hle⟩ := Subgroup.exists_index_le_card_of_leftCoset_cover cover
  have hf : (T.orbit K i.1).Finite := by
    apply Set.finite_of_ncard_ne_zero
    rw [ncard_orbit]
    exact Subgroup.FiniteIndex.index_ne_zero (H := H i)
  apply hcard.not_ge
  apply (h.of_orbit K hf).trans
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [← Nat.cast_mul, Nat.cast_le, ncard_orbit]
  rw [Finset.card_product] at hle
  exact hle

end OAI.NumberTheory.ShaFiniteness.Twist
