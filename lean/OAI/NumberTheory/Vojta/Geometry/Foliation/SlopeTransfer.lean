module

public import OAI.NumberTheory.Vojta.Geometry.Foliation.AlgebraicityCriterion
public import OAI.NumberTheory.Vojta.Geometry.Foliation.MultilinearTarget
public import OAI.NumberTheory.Vojta.Geometry.Slope.Admissibility
import OAI.NumberTheory.Vojta.Geometry.Slope.PositivePart

/-!
# Slope transfer via algebraic foliations
-/

noncomputable section
open MeasureTheory Module Function

namespace OAI.NumberTheory.Vojta.Geometry

section

variable {K : Type} [Field K] [CharZero K] {V : Type} [MeasurableSpace V] {G : GloballyValuedField K V}
    {E : Type} [AddCommGroup E] [Module K E] [FiniteDimensional K E]

public lemma SlopeInequality.unit (h : SlopeInequality) (m : AdelicMetric G E)
    (hm : m.Good) (hst : ∀ᵐ v ∂G.μ, (m v).Strict) (r : ℝ) (hr : m.MinGE r)
    (ι : Type) [Fintype ι] (t : MultilinearMap K (fun _ : ι ↦ E) K) (hne : ∃ x, t x ≠ 0)
    (c : V → ℝ) (hc : Integrable c G.μ)
    (hb : ∀ᵐ v ∂G.μ, ∀ x, (∀ i, m v (x i) ≤ 1) →
      G.abs v (t x) ≤ Real.exp (c v)) :
    (Fintype.card ι : ℝ)*r ≤ ∫ v, c v ∂G.μ := by
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  apply h (fun _ ↦ m) (fun _ ↦ hm) _ (fun _ ↦ hr) t (by rintro rfl; simp at hne) c hc
  filter_upwards [hst, hb] with v hv hb
  exact UltrametricSeminorm.multilinear_bound_scalar (fun _ ↦ hv) t _ (Real.exp_nonneg _) hb

end

namespace Foliation

variable {k K : Type} [Field k] [Field K] [Algebra k K]
    (P : Submodule K (Derivation k K K))

private lemma br_right (d e : P) (a : K) :
    P.mkQ ⁅d.val, (a • e).val⁆ = a • P.mkQ ⁅d.val, e.val⁆ := by
  have h : ⁅d.val, (a • e).val⁆ = a • ⁅d.val, e.val⁆ + d.val a • e.val := by
    ext
    simp [Derivation.commutator_apply, Derivation.leibniz]
    ring
  have he : P.mkQ e.val = 0 := by rw [← LinearMap.mem_ker, Submodule.ker_mkQ]; exact e.2
  rw [h, map_add, map_smul, map_smul, he, smul_zero, add_zero]

private def br : MultilinearMap K (fun _ : Bool ↦ ↥P) (Derivation k K K ⧸ P) := .mk'
  (fun d ↦ P.mkQ ⁅(d false).val, (d true).val⁆)
  (by
    intro d i x y
    cases i <;> simp [add_lie, lie_add])
  (by
    intro d i a x
    cases i <;> simp only [update_self, update_of_ne Bool.false_ne_true,
      update_of_ne Bool.false_ne_true.symm]
    · rw [← lie_skew (a • x).val, map_neg, br_right, ← lie_skew x.val, map_neg,
        smul_neg]
    · rw [br_right])


variable [CharZero K] [FiniteDimensional K (Derivation k K K)] {V : Type}
  [MeasurableSpace V] {G : GloballyValuedField K V} (h : SlopeInequality)
  (m : AdelicMetric G (Derivation k K K)) (hm : m.Good)
  (hv : ∀ᵐ v ∂G.μ, (m v).Strict ∧
    (∀ D, m v D ≤ 1 → ∀ x, G.abs v x ≤ 1 → G.abs v (D x) ≤ 1) ∧
    (∀ D E, m v D ≤ 1 → m v E ≤ 1 → m v ⁅D, E⁆ ≤ 1))

include h hm hv in
public lemma algebraic_of_gap (r : ℝ) (hr : 0 < r) (hp : (m.sub P).MinGE r)
    (hn : (m.quotient P.mkQ P.mkQ_surjective).MaxLE 0) :
    Involutive P ∧ HasFirst P := by
  have hst : ∀ᵐ v ∂G.μ, (m.sub P v).Strict := by
    filter_upwards [hv] with v hv x hx
    exact hv.1 x.val (fun e ↦ hx (Subtype.ext e))
  have hb : br P = 0 := by
    by_contra hne
    suffices (∑ _i : Bool, r) - (∫ _v, (0 : ℝ) ∂G.μ) ≤ 0 by
      simp at this
      linarith
    apply h.target (fun _ ↦ hm.sub P) (fun _ ↦ hp) (hm.quotient _ _) hn
      (br P) hne (fun _ ↦ 0) (integrable_zero _ _ _)
    filter_upwards [hv, hst] with v hv hst

    apply UltrametricSeminorm.multilinear_bound (fun _ ↦ hst) _ (UltrametricSeminorm.zero _) (UltrametricSeminorm.smul _) (br P)
      _ (Real.exp_nonneg _)
    rw [Real.exp_zero]
    intro x hx
    exact ((m v).quotient_le (G.nonarch v) P.mkQ P.mkQ_surjective
      ⁅(x false).val, (x true).val⁆).trans (hv.2.2 _ _ (hx false) (hx true))
  have hi : Involutive P := by
    intro d e
    apply (P.ker_mkQ.le)
    rw [LinearMap.mem_ker]
    let x (b : Bool) := if b then e else d
    exact show br P x = 0 by rw [hb]; rfl
  refine ⟨hi, first P hi (m.sub P) ?_ r hr (h.unit _ (hm.sub P) hst r hp)⟩
  filter_upwards [hv] with v hv d
  exact hv.2.1 d.val


end Foliation

open Foliation

public theorem foliationTransfer (h : SlopeInequality) : Transfer := by
  intro k K V _ _ _ _ _ _ G m hm hv hi
  obtain ⟨P, hp, ⟨r, hr, hr'⟩, hn⟩ := hm.posPart_exists
  obtain ⟨I, _, x, hx, hPx⟩ := (algebraic_of_gap P h m hm hv r hr hr' hn).2
  intro S
  rw [zero_mul, sub_nonneg]
  exact (hp S).trans (hi I x hx P hPx)

end OAI.NumberTheory.Vojta.Geometry
