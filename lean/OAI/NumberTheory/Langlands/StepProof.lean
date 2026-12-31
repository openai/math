module

public import OAI.NumberTheory.Langlands.StepAction
import OAI.NumberTheory.Langlands.RatPSD.Lift
import OAI.NumberTheory.Langlands.FundamentalCurve.Steps.StepsExtension
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Step action on height spaces — existence
-/


noncomputable section


namespace OAI.NumberTheory.Langlands.FundamentalCurve.Steps

open scoped InnerProductSpace

variable {R : Type} [CommRing R]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem sign_symm (S : H →L[ℂ] H) (h : S * S = 1) (n : ‖S‖ ≤ 1) :
    star S = S := by
  have h' (x) : S (S x) = x := congrArg (· x) h
  have n' (x) : ‖S x‖ ≤ ‖x‖ := by simpa using S.le_of_opNorm_le n x
  let iso : H →ₗᵢ[ℂ] H := ⟨S.toLinearMap,fun x => (n' x).antisymm (by
    simpa [h'] using n' (S x))⟩
  ext x
  refine ext_inner_left ℂ fun y => ?_
  change ⟪y,S.adjoint x⟫_ℂ = _
  rw [S.adjoint_inner_right]
  have e : ⟪S y,S (S x)⟫_ℂ = ⟪y,S x⟫_ℂ := iso.inner_map_map y (S x)
  rwa [h'] at e

private theorem passive_symm (f : LCQ R →+* H →L[ℂ] H) (hf : ∀ c, ‖f c‖ ≤ ‖c‖)
    (c : LCQ R) : star (f c) = f c := by
  let s (v : ℚ) := LCQ.mk _ (c.isLocallyConstant.comp fun x => if x = v then (1:ℚ) else -1)
  have e v x : s v x = if c x = v then 1 else -1 := rfl
  have hs v : star (f (s v)) = f (s v) := by
    refine sign_symm _ ?_ ((hf _).trans ((LCQ.norm_le _ zero_le_one).2 fun x => ?_))
    · rw [← map_mul, ← map_one f]
      exact congrArg f (LCQ.ext fun x => by simp only [LCQ.mul_apply,e]; split <;> simp)
    · rw [e]; split <;> simp
  let Vs := c.range_finite.toFinset
  have hc : c = ∑ v ∈ Vs, (v/2) • (s v + 1) := by
    ext x
    rw [LCQ.sum_apply, Finset.sum_eq_single (c x)]
    · simp only [LCQ.smul_apply,LCQ.add_apply,e,↓reduceIte,LCQ.one_apply,smul_eq_mul]
      ring
    · intro _ _ n
      simp [e,Ne.symm n]
    · simp [Vs]
  let := Module.compHom (H →L[ℂ] H) (algebraMap ℚ ℂ)
  rw [hc]
  simp only [map_sum, map_rat_smul, map_add, map_one, star_sum, star_rat_smul, star_add,
    star_one, hs]

open scoped CStarAlgebra in
theorem passive (f : LCQ R →+* H →L[ℂ] H) (hf : ∀ c, ‖f c‖ ≤ ‖c‖) :
    ∃ F : Steps (PrimeSpectrum R) →⋆ₐ[ℂ] H →L[ℂ] H, Continuous F ∧ ∀ x, F (ofLCQ x) = f x := by
  obtain ⟨F,h⟩ := extendsLCQStar f hf (passive_symm f hf)
  have := (closed (X := PrimeSpectrum R)).completeSpace_coe
  let : CStarAlgebra (Steps (PrimeSpectrum R)) := {}
  let : CStarAlgebra (H →L[ℂ] H) := {}
  refine ⟨F, AddMonoidHomClass.continuous_of_bound F 1 fun x => ?_, h⟩
  rw [one_mul]
  exact NonUnitalStarAlgHom.norm_apply_le _ x

end OAI.NumberTheory.Langlands.FundamentalCurve.Steps

namespace OAI.NumberTheory.Langlands.RatPSD
open FundamentalCurve Forms CategoryTheory

variable {k : Type} [Field k] [Points k] {R : CommAlgCat.{0} k}
  {q : RatPSD (Phi R)} [q.TurnInvariant]

private theorem acoustic (h : q.IsLCQ) (c : LCQ R) :
    ∃ T : q.H →L[ℂ] q.H, ‖T‖ ≤ ‖c‖ ∧ ∀ p, T (q.of p) = q.of (c • p) := by
  let f : Phi R →ₗ[ℚ] Phi R := c • LinearMap.id
  have b (p) : q.norm (f p) ≤ ‖c‖ * q.norm p := by
    rw [← norm_of, ← norm_of, ← sq_le_sq₀ (by positivity) (by positivity), mul_pow,
      q.norm_of_sq, q.norm_of_sq]
    exact h c p
  let T := q.map q f
  have e : ∀ p, T (q.of p) = q.of (f p) := q.map_of q b
  have i (x) : T (Complex.I • x) = Complex.I • T x := by
    refine q.denseRange_of.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun p => ?_
    rw [← of_turn, e, e, ← of_turn]
    exact congrArg q.of (Phi.i_lcq_smul c p).symm
  have s (z : ℂ) (x) : T (z • x) = z • T x := by
    rw [← Complex.re_add_im z, add_smul, map_add, add_smul, mul_smul, mul_smul]
    simp only [Complex.coe_smul, map_smul, i]
  exact ⟨{ toFun := T
           map_add' := map_add T
           map_smul' := s
           cont := T.continuous },
    q.norm_map_le q (by positivity) b, e⟩

public theorem stepAction : StepAction where
  exists_action {k} _ _ {R} {q} _ h := by
    choose T b e using acoustic h
    have ext (A B : q.H →L[ℂ] q.H) (h : ∀ p, A (q.of p) = B (q.of p)) : A = B :=
      ContinuousLinearMap.ext fun x => q.denseRange_of.induction_on x
        (isClosed_eq A.continuous B.continuous) h
    let f : LCQ R →+* q.H →L[ℂ] q.H :=
      { toFun := T
        map_zero' := ext _ _ fun p => by simp [e]
        map_add' _ _ := ext _ _ fun p => by simp [e,add_smul]
        map_one' := ext _ _ fun p => by simp [e]
        map_mul' _ _ := ext _ _ fun p => by simp [e,mul_smul] }
    obtain ⟨a,c,w⟩ := Steps.passive f b
    exact ⟨a,c,fun x p => by rw [w]; exact e x p⟩

end OAI.NumberTheory.Langlands.RatPSD
