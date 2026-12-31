module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Carry
public import OAI.NumberTheory.Langlands.UDual.CompactCasimir
import OAI.NumberTheory.Langlands.UDual.CasimirBasic
import OAI.NumberTheory.Langlands.UDual.Schur

/-!
# Angular pitch for a simple algebra

The square law determines the rate in terms of the Casimir.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

open scoped RealInnerProductSpace Analysis.Langlands.Frobenius
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type} [Group A] [TopologicalSpace A]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ}

variable {J : Wheel A V}

private lemma live (h : J ≠ 0) :
    ∃ v ≠ 0, ∃ (n : ℕ) (z : Fin n → LieAlg A), Packet J v z ∧ 0 < ∑ i, ‖z i‖^2 := by
  obtain ⟨x,v,ne⟩ : ∃ x v, J x v ≠ 0 := by
    by_contra! k
    exact h (LinearMap.ext (fun x => ContinuousLinearMap.ext (k x)))
  obtain ⟨n,z,p⟩ := exists_packet J v
  refine ⟨v,by rintro rfl; exact ne (map_zero _),n,z,p,?_⟩
  by_contra! k
  have eq := le_antisymm k (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have g i : z i = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp eq i (Finset.mem_univ i)))
  exact ne (inner_self_eq_zero.mp ((p x x).trans (by simp [g])))

variable [IsCompactLie A] [LieAlgebra.IsSimple ℝ (LieAlg A)]
open Module

private lemma tone (X : UDual A) (x : LieAlg A) :
    (finrank ℝ (LieAlg A) : ℝ) * tau (X.diff x * X.diff x) =
      (-(X.casimir) * X.dim) * ‖x‖^2 := by
  obtain ⟨c,k⟩ := cyclic.pair X.diff (fun _ => Commute.one_right _)
  have e y : tau (X.diff y * X.diff y) = c * ‖y‖^2 := by
    simpa only [mul_one,real_inner_self_eq_norm_sq] using k y y
  let b := stdOrthonormalBasis ℝ (LieAlg A)
  have l : ∑ i, (X.diff (b i))^2 = (-X.casimir) • 1 := by
    rw [X.sum_diff_sq, ← Complex.ofReal_neg, Complex.coe_smul]
  have t := congrArg tau l
  rw [map_sum,map_smul,tau_one,smul_eq_mul] at t
  simp_rw [sq,e,b.orthonormal.1] at t
  rw [e,← t]
  simp [mul_assoc]

lemma pitch (h : J ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ X d, SquareLaw J X d → d * (d+1) = c * X.casimir := by
  obtain ⟨v,vn,n,z,p,pos⟩ := live h
  let r : ℝ := finrank ℝ (LieAlg A)
  have rp : 0 < r := by
    obtain ⟨x,y,ne⟩ := exists_bracket (LieAlg A)
    have : Nontrivial (LieAlg A) := ⟨_,_,ne⟩
    unfold r
    exact_mod_cast finrank_pos (R:=ℝ) (M:=LieAlg A)
  refine ⟨(∑ i, ‖z i‖^2) / (r * ‖v‖^2), by positivity, fun X d k => ?_⟩
  have xn : (X.dim : ℝ) ≠ 0 := by exact_mod_cast X.dim_pos.ne'
  have t := congrArg (fun m => (finrank ℝ (LieAlg A) : ℝ)*tau m)
    (squareLaw_iff.mp k v)
  beta_reduce at t
  rw [p.energy,map_sum,map_smul,tau_one,smul_eq_mul,Finset.mul_sum] at t
  simp_rw [tone] at t
  rw [← Finset.mul_sum] at t
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  apply mul_right_cancel₀ xn
  unfold r
  linear_combination t

structure ScaleLaw (J : Wheel A V) (d : UDual A → ℝ) : Prop where
  nonneg : ∀ X, 0 ≤ d X
  scale : ∃ c : ℝ, 0 < c ∧ ∀ X, d X * (d X+1) = c * X.casimir
  unique : ∀ X r, 0 ≤ r → SquareLaw J X r → d X = r

lemma pitch_rates (h : J ≠ 0) : ∃ d, ScaleLaw J d := by
  obtain ⟨c,hc,e⟩ := pitch h
  let d (X : UDual A) := (Real.sqrt (1 + 4 * (c * X.casimir)) - 1)/2
  have u X : 1 ≤ 1 + 4 * (c * UDual.casimir (X : UDual A)) :=
    le_add_of_nonneg_right (mul_nonneg (by norm_num) (mul_nonneg hc.le X.casimir_nonneg))
  have n X : 0 ≤ d X := by
    unfold d
    have k := Real.sqrt_le_sqrt (u X)
    rw [Real.sqrt_one] at k
    linarith
  have l X : d X * (d X+1) = c * X.casimir := by
    unfold d
    linear_combination (Real.sq_sqrt (zero_le_one.trans (u X)))/4
  refine ⟨d,n,⟨c,hc,l⟩,fun X r hr k => ?_⟩
  have t : (d X-r)*(d X+r+1) = 0 := by linear_combination l X - e X r k
  exact sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_right (by linarith [n X]))

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon
