module

public import OAI.NumberTheory.Vojta.Geometry.LogDifferential.Basic
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.Derivation.MapCoeffs
import OAI.NumberTheory.Transcendence.Deep.Gauss.Core
import OAI.NumberTheory.Vojta.Geometry.LogDifferential.FieldTower
import OAI.NumberTheory.Vojta.Geometry.LogDifferential.UnitCriterion

/-!
# Local determinant bound under algebraic extension

When applying the tangent slope bound to points over extensions of the
base field we encounter a loss from ramification. This is at most a
rank-one loss on the matrix of log derivatives, controlled by the value
of a base uniformizer in the GloballyValuedField limit. If the functions evaluated are
units, we save strictly: afterwards the value-group step gives the
correct discriminant cost with coefficient **one**.
-/

public section

open KaehlerDifferential

namespace OAI.NumberTheory.Vojta.Geometry.DlogIsometry

variable {N : Type} [Field N] {ι : Type} [Fintype ι] [DecidableEq ι]
    (w : AbsoluteValue N ℝ) (hw : IsNonarchimedean w)

include hw

private theorem det_integral (M : Matrix ι ι N) (h : ∀ i j, w (M i j) ≤ 1) :
    w M.det ≤ 1 ∧ (∀ i, (∀ j, w (M i j) < 1) → w M.det < 1) := by
  let v := OAI.NumberTheory.Transcendence.Gauss.toValuation w hw
  let O := v.valuationSubring
  let A : Matrix ι ι O := Matrix.of fun i j => ⟨M i j, h i j⟩
  let red := IsLocalRing.residue O
  have zero (x : O) : red x = 0 ↔ w x < 1 :=
    (IsLocalRing.residue_eq_zero_iff x).trans (Valuation.mem_maximalIdeal_iff N v)
  have he : (A.det : N) = M.det := (algebraMap O N).map_det A
  rw [← he]
  refine ⟨A.det.property, fun i hi => ?_⟩
  rw [← zero, red.map_det]
  exact Matrix.det_eq_zero_of_row_eq_zero i (fun j => (zero (A i j)).mpr (hi j))

private theorem det_rank_one
    (M : Matrix ι ι N) (d c : ι → N) (t : N) (ht : 0 < w t) (hlt : w t < 1)
    (hd : ∀ i, w (d i) ≤ 1) (hc : ∀ j, w (c j) ≤ 1)
    (hM : ∀ i j, w (M i j - c j * (t⁻¹ * d i)) ≤ 1) :
    w M.det ≤ (w t)⁻¹ ∧ ((∀ j, w (c j) < 1) → w M.det < (w t)⁻¹) := by
  have ht0 : t ≠ 0 := fun h => (ne_of_gt ht) (by rw [h, map_zero])
  let A := Matrix.of fun i j => M i j - c j * (t⁻¹ * d i)
  let B := Matrix.of fun i (_ : Unit) => -d i
  let C := Matrix.of fun (_ : Unit) j => c j
  let T := Matrix.of fun (_ _ : Unit) => t
  let : Invertible T := {
    invOf := Matrix.of fun _ _ => t⁻¹
    invOf_mul_self := by ext ⟨⟩ ⟨⟩; simp [Matrix.mul_apply, T, ht0]
    mul_invOf_self := by ext ⟨⟩ ⟨⟩; simp [Matrix.mul_apply, T, ht0]
  }
  have he : A - B * ⅟ T * C = M := by
    rw [show ⅟ T = Matrix.of (fun _ _ => t⁻¹) from rfl]
    ext i j
    simp [Matrix.mul_apply, A, B, C, mul_comm]
  have h := det_integral w hw (Matrix.fromBlocks A B C T) (by
    rintro (i|i) (j|j)
    · exact hM i j
    · change w (-d i) ≤ _
      rw [w.map_neg]
      exact hd _
    · exact hc _
    · exact hlt.le)
  have ht' : T.det = t := Matrix.det_unique T
  rw [Matrix.det_fromBlocks₂₂, ht', he, map_mul] at h
  rw [← one_div, le_div_iff₀' ht, lt_div_iff₀' ht]
  refine ⟨h.1, fun hstrict => h.2 (.inr ()) ?_⟩
  rintro (j|j)
  · exact hstrict _
  · exact hlt

variable {k : Type} [Field k] [Algebra k N]

private theorem bound_span (f : Ω[N⁄k] →ₗ[N] N) (S : Set Ω[N⁄k])
    (hf : ∀ v ∈ S, w (f v) ≤ 1) {v : Ω[N⁄k]}
    (hv : v ∈ Submodule.span (OAI.NumberTheory.Transcendence.Gauss.toValuation w hw).valuationSubring S) :
    w (f v) ≤ 1 := by
  induction hv using Submodule.span_induction with
  | mem x h => exact hf x h
  | zero => simp
  | add _ _ _ _ ha hb =>
    rw [map_add]
    exact (hw _ _).trans (max_le ha hb)
  | smul a _ _ hx =>
    rw [← IsScalarTower.algebraMap_smul N, map_smul, smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_left (w.nonneg _) a.property).trans hx

variable (K : Type) [Field K] [Algebra k K] [Algebra K N] [IsScalarTower k K N]
    [CharZero N] [Algebra.IsAlgebraic K N]

private theorem mem_span (h : DlogIsometry) (hk : ∀ x, w (algebraMap k N x) ≤ 1) (y : N) :
    dlog k y ∈ Submodule.span (OAI.NumberTheory.Transcendence.Gauss.toValuation w hw).valuationSubring
      (Set.range (fun x => dlog k (algebraMap K N x))) := by
  have : CharZero k := CharZero.of_module N
  exact h.restrict k K _ hk _ (dlog_mem k _ _) (by rw [span_dlog_of_algebraic]; trivial)

/-- If the restrictions respect the dlog bound, so do the extensions. -/
theorem det_log (h : DlogIsometry) (hk : ∀ x, w (algebraMap k N x) ≤ 1)
    (f : ι → Ω[N⁄k] →ₗ[N] N)
    (hf : ∀ i x, w (f i (dlog k (algebraMap K N x))) ≤ 1)
    (a : ι → N) :
    w (Matrix.of fun i j => f i (dlog k (a j))).det ≤ 1 := by
  exact (det_integral w hw _ fun i j =>
    bound_span w hw _ _
      (by rintro _ ⟨x, rfl⟩; exact hf _ _) (mem_span w hw K h hk (a j))).1

omit hw [CharZero N] in
private theorem dlog_zpow_aux {x : N} (hx : x ≠ 0) (n : ℤ) :
    dlog k (x ^ n) = n • dlog k x := by
  unfold dlog
  rw [Derivation.leibniz_zpow, smul_comm _ n, smul_smul, zpow_sub₀ hx, zpow_one,
    div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ hx), one_mul]

private theorem split_pole (h : DlogIsometry) (hk : ∀ x, w (algebraMap k N x) ≤ 1)
    (π : K) (hπ : 0 < w (algebraMap K N π)) (hlt : w (algebraMap K N π) < 1)
    (hd : ∀ x : K, x ≠ 0 → ∃ n : ℤ, w (algebraMap K N x) = w (algebraMap K N π) ^ n)
    (y : N) :
    ∃ c : N, w c ≤ 1 ∧ (w y = 1 → w c < 1) ∧
      dlog k y - c • dlog k (algebraMap K N π) ∈
        Submodule.span (OAI.NumberTheory.Transcendence.Gauss.toValuation w hw).valuationSubring
          ((fun x => dlog k (algebraMap K N x)) '' {x | w (algebraMap K N x) = 1}) := by
  let O := (OAI.NumberTheory.Transcendence.Gauss.toValuation w hw).valuationSubring
  let e := algebraMap K N
  let S := Submodule.span O ((fun x => dlog k (e x)) '' {x | w (e x) = 1})
  have h0 : e π ≠ 0 := (map_ne_zero w).mp hπ.ne'
  have hy : dlog k y ∈ S ⊔ Submodule.span O {dlog k (e π)} := by
    refine Submodule.span_le.mpr ?_ (mem_span w hw K h hk y)
    rintro _ ⟨x, rfl⟩
    change dlog k (e x) ∈ _
    by_cases hx : x = 0
    · rw [hx, map_zero, dlog_zero]; exact zero_mem _
    obtain ⟨n, hn : w (e x) = w (e π) ^ _⟩ := hd x hx
    refine Submodule.mem_sup.mpr ⟨dlog k (e (x / π ^ n)),
      Submodule.subset_span ⟨_, ?_, rfl⟩, dlog k (e π ^ n), ?_, ?_⟩
    · change w (e _) = 1
      rw [map_div₀, map_zpow₀, map_div₀, map_zpow₀, hn, div_self (zpow_ne_zero _ hπ.ne')]
    · rw [dlog_zpow_aux h0]
      exact zsmul_mem (Submodule.subset_span (Set.mem_singleton _)) _
    · rw [map_div₀, map_zpow₀, dlog_div _ ((map_ne_zero e).mpr hx) (zpow_ne_zero _ h0),
        sub_add_cancel]
  obtain ⟨z, hz, u, hu, he⟩ := Submodule.mem_sup.mp hy
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
  have hdif : dlog k y - (c : N) • dlog k (e π) ∈ S := by
    rw [← he, show (c : N) = algebraMap O N c from rfl, IsScalarTower.algebraMap_smul,
      add_sub_cancel_right]
    exact hz
  refine ⟨c, c.property, fun hy1 => ?_, hdif⟩
  by_contra! hge
  have hc : w (c : N) = 1 := le_antisymm c.property hge
  have hc0 : (c : N) ≠ 0 := (map_ne_zero w).mp (hc ▸ one_ne_zero)
  let U := Submodule.span O (dlog k '' {y : N | y ∈ O ∧ y⁻¹ ∈ O})
  have hgen {x : N} (hx : w x = 1) : dlog k x ∈ U :=
    Submodule.subset_span ⟨_, ⟨hx.le, (show w x⁻¹ ≤ 1 by rw [map_inv₀, hx, inv_one])⟩, rfl⟩
  have hs : S ≤ U := Submodule.span_le.mpr (by rintro _ ⟨_, ha, rfl⟩; exact hgen ha)
  have hpi : dlog k (e π) ∈ U := by
    have hm := U.sub_mem (hgen hy1) (hs hdif)
    rw [sub_sub_cancel] at hm
    let b : O := ⟨(c : N)⁻¹, show w _ ≤ 1 by rw [map_inv₀, hc, inv_one]⟩
    have hm' := U.smul_mem b hm
    rw [← IsScalarTower.algebraMap_smul N, smul_smul, show algebraMap O N b = (c : N)⁻¹ from rfl,
      inv_mul_cancel₀ hc0, one_smul] at hm'
    exact hm'
  have : CharZero k := CharZero.of_module N
  have hh : w ((algebraMap K N π)⁻¹) ≤ 1 := (h.unit k O hk _ hpi).2
  rw [map_inv₀, inv_le_one₀ hπ] at hh
  exact hlt.not_ge hh

/-- For a discrete restriction, there is a potential loss, but only in
a single direction. The inequality is strict for units. -/
theorem det_discrete (h : DlogIsometry) (hk : ∀ x, w (algebraMap k N x) ≤ 1)
    (π : K) (hπ : 0 < w (algebraMap K N π)) (hlt : w (algebraMap K N π) < 1)
    (hd : ∀ x : K, x ≠ 0 → ∃ n : ℤ, w (algebraMap K N x) = w (algebraMap K N π) ^ n)
    (f : ι → Ω[N⁄k] →ₗ[N] N)
    (hf : ∀ i x, w (algebraMap K N x) ≤ 1 → w (f i (D k N (algebraMap K N x))) ≤ 1)
    (a : ι → N) :
    w (Matrix.of fun i j => f i (dlog k (a j))).det ≤ (w (algebraMap K N π))⁻¹ ∧
    ((∀ j, w (a j) = 1) →
      w (Matrix.of fun i j => f i (dlog k (a j))).det < (w (algebraMap K N π))⁻¹) := by
  choose c hc using (fun j => split_pole w hw K h hk π hπ hlt hd (a j))
  have hh := det_rank_one w hw (Matrix.of fun i j => f i (dlog k (a j)))
    (fun i => f i (D k N (algebraMap K N π))) c _ hπ hlt
    (fun i => hf i _ hlt.le) (fun j => (hc j).1) (by
      intro i j
      have hb := bound_span w hw (f i) _ (by
        rintro _ ⟨x, hx, rfl⟩
        change w (f i (dlog k (algebraMap K N x))) ≤ _
        change w (algebraMap K N x) = 1 at hx
        rw [dlog, map_smul, smul_eq_mul, map_mul, map_inv₀, hx, inv_one, one_mul]
        exact hf i x hx.le) (hc j).2.2
      simpa only [Matrix.of_apply, dlog, map_sub, map_smul, smul_eq_mul] using hb)
  exact ⟨hh.1, fun hu => hh.2 fun j => (hc j).2.1 (hu j)⟩

open Polynomial in
omit [CharZero N] [Algebra.IsAlgebraic K N] in
/-- For units that are étale over the smaller valuation ring in a
polynomial chart, there is no loss. -/
theorem det_etale
    (f : ι → Ω[N⁄k] →ₗ[N] N)
    (hf : ∀ i x, w (algebraMap K N x) ≤ 1 → w (f i (D k N (algebraMap K N x))) ≤ 1)
    (a : ι → N)
    (ha : ∀ j, w (a j) = 1)
    (het : ∀ j, ∃ p : K[X], aeval (a j) p = 0 ∧
      (∀ i, w (algebraMap K N (p.coeff i)) ≤ 1) ∧
      w (aeval (a j) (derivative p)) = 1) :
    w (Matrix.of fun i j => f i (dlog k (a j))).det ≤ 1 := by
  refine (det_integral w hw _ ?_).1
  intro i j
  rw [Matrix.of_apply, dlog, map_smul, smul_eq_mul, map_mul, map_inv₀, ha, inv_one, one_mul]
  obtain ⟨p, hp, hc, hd⟩ := het j
  let d := (f i).compDer (D k N)
  have h := d.apply_aeval_eq (a j) p
  rw [hp, map_zero, smul_eq_mul] at h
  change w (d (a j)) ≤ 1
  rw [← one_mul (w _), ← hd, ← map_mul, eq_neg_of_add_eq_zero_right h.symm, w.map_neg, hd]
  rw [p.as_sum_support, map_sum, map_sum, map_sum]
  let O := (OAI.NumberTheory.Transcendence.Gauss.toValuation w hw).valuationSubring
  change (∑ _ ∈ _, _) ∈ O
  apply sum_mem
  intro n _
  rw [Derivation.mapCoeffs_monomial, PolynomialModule.map_single, PolynomialModule.eval_single,
    smul_eq_mul]
  exact mul_mem (pow_mem (show a j ∈ O from (ha j).le) _) (hf _ _ (hc n))

end OAI.NumberTheory.Vojta.Geometry.DlogIsometry
