module

public import OAI.NumberTheory.Transcendence.Schanuel.Places.Height
public import OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.Sheets
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Roots
import OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.Root
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm

/-!
# Height bounds from bounds on generators

A polynomial equation for an element algebraic over a family of bounded generators gives a bound
at each place. Applying the product formula to the leading coefficient bounds the height of the
element.
-/

namespace OAI.NumberTheory.Transcendence.Schanuel.Places

variable {ι : Type} {b : ι → ℂ} {C : ℝ}

@[expose] public def Box (b : ι → ℂ) (C : ℝ) (v : Place) : Prop :=
  ∀ i, v.abv (b i) ≤ Real.exp (C * v.a)

@[expose] public def Supports (μ : Law) (b : ι → ℂ) (C : ℝ) : Prop :=
  ∀ {f}, Light f → (∀ v, Box b C v → 0 ≤ f v) → 0 ≤ μ.mean f

namespace Box

open scoped MvPolynomialNorm
open MvPolynomial

noncomputable def bill (C : ℝ) (P : MvPolynomial ι ℤ) :=
  ‖P‖ * Real.exp (P.totalDegree * C)

lemma abv_aeval (hc : 0 ≤ C) {v : Place} (hv : Box b C v)
    {P : MvPolynomial ι ℤ} {r : ℝ} (hr : bill C P ≤ Real.exp r) :
    v.abv (aeval b P) ≤ Real.exp (r * v.a) := by
  cases v with
  | arch σ =>
    have hb (i) : ‖σ (b i)‖ ≤ Real.exp C := by simpa using hv i
    rw [Place.a_arch, mul_one, Place.abv_arch]
    change ‖(((σ.toAlgHom.restrictScalars ℤ).comp (aeval b)) P)‖ ≤ _
    rw [comp_aeval]
    refine (norm_eval₂Hom_le_pow (φ := algebraMap ℤ ℂ) ?_
      (Real.one_le_exp hc) hb P).trans ?_
    · intro z
      simpa using norm_zsmul_le z (1 : ℂ)
    · rwa [← Real.exp_nat_mul]
  | fin v =>
    rw [Place.a_fin, mul_zero, Real.exp_zero, Place.abv_fin]
    clear hr
    induction P using MvPolynomial.induction_on with
    | C z => simpa using (Place.fin v).int_le z
    | add P Q ih jh =>
      rw [map_add]
      exact (v.nonarch ..).trans (max_le ih jh)
    | mul_X P i ih =>
      rw [map_mul, map_mul, aeval_X]
      exact (mul_le_of_le_one_left (v.abv.nonneg _) ih).trans (by simpa using hv i)

-- As Arith.Emb.abv_root_le; the final subtraction pays by product formula.
lemma root (v : Place) {P : Polynomial ℂ} (hp : P ≠ 0) {x : ℂ}
    (hx : P.IsRoot x) {r : ℝ} (h : ∀ i, v.abv (P.coeff i) ≤ Real.exp r) :
    max (v.log x) 0 ≤ v.a + (r - v.log P.leadingCoeff) := by
  have hl := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hm : 0 ≤ r - v.log P.leadingCoeff := sub_nonneg.mpr ((v.abv_le_exp_iff hl r).mp (h _))
  apply v.max_log_le (add_nonneg v.a_nonneg hm)
  have hb i : v.abv (P.coeff i) ≤
      Real.exp (r - v.log P.leadingCoeff) * v.abv P.leadingCoeff := by
    rw [Place.log, Real.exp_sub, Real.exp_log (v.abv.pos hl),
      div_mul_cancel₀ _ (v.abv.pos hl).ne']
    exact h i
  cases v with
  | arch σ =>
    rw [Place.a_arch, Real.exp_add, ← Place.norm_hom]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (show 2 ≤ Real.exp 1 by
      simpa [one_add_one_eq_two] using Real.add_one_le_exp 1) (Real.exp_nonneg _))
    let f := (Place.arch σ).hom
    refine Arith.norm_root_le (P := P.map f) (by simpa) hx.map (fun i => ?_)
    rw [Polynomial.coeff_map, Polynomial.leadingCoeff_map]
    exact hb i
  | fin v =>
    rw [Place.a_fin, zero_add]
    exact Arith.abv_root_le _ v.nonarch hp hx hb

open Arith.Elim

lemma pay (hc : 0 ≤ C) {P : MvPolynomial (Option ι) ℤ} {x : ℂ}
    (h : Holds b P x) {r : ℝ}
    (hr : ∀ i, bill C ((optionEquivLeft ℤ ι P).coeff i) ≤ Real.exp r) :
    ∃ y : ℂ, y ≠ 0 ∧ ∀ v : Place, Box b C v →
      max (v.log x) 0 ≤ (1+r) * v.a - v.log y := by
  refine ⟨_,Polynomial.leadingCoeff_ne_zero.mpr h.1, fun v hv => ?_⟩
  rw [add_mul, one_mul, add_sub_assoc]
  refine root v h.1 h.2 (fun i => ?_)
  rw [coeff_atTuple]
  exact abv_aeval hc hv (hr i)

public theorem order_unit (tb : IsTranscendenceBasis ℚ b) (hc : 0 ≤ C) (x : ℂ) :
    ∃ r : ℝ, ∃ y : ℂ, y ≠ 0 ∧ ∀ v : Place, Box b C v →
      v.log y ≤ r * v.a - |v.log x| := by
  by_cases hx : x = 0
  · exact ⟨0,1,one_ne_zero,fun _ _ => by simp [hx]⟩
  have := (IsFractionRing.isAlgebraic_iff' ℤ ℤ ℚ).mp inferInstance
  have tb' := (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℤ ℚ).mpr tb
  obtain ⟨P,h⟩ := exists_holds_of_ring b (tb'.isAlgebraic.1 x)
  obtain ⟨r,hr⟩ :=
    ((optionEquivLeft ℤ ι P).finite_range_coeff.image (bill C)).bddAbove
  obtain ⟨y,hy,hp⟩ := pay hc h (fun i =>
    (hr ⟨_, Set.mem_range_self i, rfl⟩).trans (Real.le_exp_log _))
  refine ⟨2 * (1+Real.log r), y*y*x, mul_ne_zero (mul_ne_zero hy hy) hx, fun v hv => ?_⟩
  rw [v.log_mul (mul_ne_zero hy hy) hx, v.log_mul hy hy,
    le_sub_comm, abs_le']
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (hp v hv)
  constructor
  · linarith only [h₁]
  · linarith only [h₂]

-- As in Arith.norm_aeval_le
lemma bill_le [Finite ι] (hc : 0 ≤ C) {P : MvPolynomial ι ℤ} {d : ℝ}
    (h : Arith.IntMvSize d d P) :
    bill C P ≤ Real.exp ((Nat.card ι + 1 + C) * d) := by
  rw [add_mul, add_mul, one_mul, mul_comm C, Real.exp_add]
  refine mul_le_mul ?_ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h.deg hc))
    (Real.exp_nonneg _) (Real.exp_nonneg _)
  rw [norm_eq_sum, Real.exp_add]
  refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ => h.coeff i)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Arith.card_support_exp h.deg) (Real.exp_nonneg _)

open PolynomialGap

public theorem height {m : ℕ} {a : Fin m → ℂ} {μ : Law} (hs : Supports μ a C)
    (hc : 0 ≤ C) (ha : AlgebraicIndependent ℚ a) {H : ℕ} {x : ℂ}
    (hx : SizedRoot a H x) :
    μ.h x ≤ 1 + (m + 1 + C) * H := by
  obtain ⟨P,d,bp,pn,e⟩ := hx
  have hp : Holds a P x := ⟨atTuple_ne ha pn, by rw [Polynomial.IsRoot,eval_atTuple]; exact e⟩
  have sz : Arith.IntMvSize H H P := ⟨Nat.cast_le.mpr d, bp⟩
  obtain ⟨y,_,hy⟩ := pay hc hp (fun i => bill_le hc (sz.optionCoeff i))
  have hn := hs
    (LogBoundedOn.sub (.sub (.const_mul _ .a) (.log y)) (.max (.log x) .zero))
    (fun v hv => sub_nonneg.mpr (hy v hv))
  simpa [mean_sub, mean_const_mul, Law.h] using hn

end Box
end OAI.NumberTheory.Transcendence.Schanuel.Places
