module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier.Square
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Phi.SquareLift

/-! Height of a tensor on a fixed algebra, det:contraction. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier

open Analysis.Langlands

open FundamentalCurve Forms

section
variable {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]

public theorem inf_seminorm (f : E → Set ℝ) (values : ∀ x, (f x).Nonempty)
    (pos : ∀ {x t}, t ∈ f x → 0 ≤ t)
    (add : ∀ {x y s t}, s ∈ f x → t ∈ f y → ∃ r ∈ f (x+y), r ≤ s + t)
    (smul : ∀ (c : 𝕜) {x s}, s ∈ f x → ‖c‖ * s ∈ f (c • x)) :
    ∃ p : Seminorm 𝕜 E, ∀ x, IsGLB (f x) (p x) := by
  let p x := sInf (f x)
  have hp (x) : IsGLB (f x) (p x) := isGLB_csInf (values x) ⟨0, fun _ => pos⟩
  have zero : p 0 = 0 := by
    obtain ⟨s,h⟩ := values 0
    have : 0 ∈ f 0 := by simpa using smul 0 h
    exact le_antisymm ((hp 0).1 this) ((hp 0).2 (fun _ => pos))
  refine ⟨.ofSMulLE p zero ?_ ?_, hp⟩
  · intro x y
    rw [← sub_le_iff_le_add]
    refine (hp x).2 fun s hs => ?_
    rw [sub_le_iff_le_add, add_comm s, ← sub_le_iff_le_add]
    refine (hp y).2 fun t ht => ?_
    rw [sub_le_iff_le_add, add_comm t]
    obtain ⟨_,hr,e⟩ := add hs ht
    exact ((hp _).1 hr).trans e
  · intro c x
    obtain rfl|hc := eq_or_ne c 0
    · simp [zero]
    rw [← div_le_iff₀' (norm_pos_iff.mpr hc)]
    exact (hp x).2 fun s hs => (div_le_iff₀' (norm_pos_iff.mpr hc)).mpr
      ((hp _).1 (smul c hs))
end

variable {k : Type} [Field k] [Points k] {R : CommAlgCat.{0} k} (a : Trop.Price k R)

/-- Characterization of γ_A. -/
public structure Gamma (p : Seminorm ℝ (PSquare ℝ a.q.H)) : Prop where
  ordinary (x) : IsGLB {y | ∃ D, Phi.SquareLift x D ∧ y = a |D|} (p (intoSquare a.q x))
  norm (z) : p z ≤ ‖z‖

open Classical in
public def gamma : Seminorm ℝ (PSquare ℝ a.q.H) :=
  if h : ∃ p, Gamma a p then h.choose else 0

variable [Points.HeightAPI k]

private theorem lift_nonnegative (h : Trop.ManyUnits k R) (x : Phi R) :
    ∃ D, Phi.Lift x D ∧ 0 ≤ D := by
  obtain ⟨d,hd,u,hu,one,_⟩ := Phi.unit_coord h x
  have hn : (0 : ℚ) < 2 * d^2 := by positivity
  refine ⟨(2 * (d:ℚ)^2)⁻¹ • hu.term, ⟨d,hd,u,hu,?_⟩, smul_nonneg (by positivity) ?_⟩
  · rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  · refine Trop.le_of_exp (fun t => ?_)
    rw [map_zero, WithZero.exp_zero, BillAtom.Coord.term, Trop.exp_eval_of_tuple]
    exact Finset.le_sup_of_le (Finset.mem_univ none) (by simp [one])

omit [Points k] [Points.HeightAPI k] in
private theorem abs_smul (c : ℚ) (D : Trop k R) : |c • D| = |c| • |D| := by
  have same : |c • D| = |(|c|) • D| := by
    rcases le_total 0 c with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, neg_smul, abs_neg]
  rw [same]
  refine Trop.ext (fun t => ?_)
  rw [Trop.eval_abs, map_smul, map_smul, Trop.eval_abs]
  rcases le_total 0 (Trop.eval t D) with h|h
  · rw [abs_of_nonneg h, abs_of_nonneg (smul_nonneg (abs_nonneg _) h)]
  · rw [abs_of_nonpos h]
    rw [← abs_neg, ← smul_neg, abs_of_nonneg (smul_nonneg (abs_nonneg _) (neg_nonneg.mpr h))]

public theorem gamma_spec (h : Trop.ManyUnits k R) : Gamma a (gamma a) := by
  have exists_onQ :
      ∃ p : Seminorm ℚ (Square ℚ (Phi R)),
        ∀ x, IsGLB {y | ∃ D, Phi.SquareLift x D ∧ y = a |D|} (p x) := by
    apply inf_seminorm
    · intro x
      obtain ⟨D,d⟩ := Phi.exists_squareLift h.isFlatRing x
      exact ⟨_,D,d,rfl⟩
    · rintro _ _ ⟨D,_,rfl⟩
      exact a.nonneg' (abs_nonneg _)
    · rintro x y _ _ ⟨D,d,rfl⟩ ⟨E,e,rfl⟩
      exact ⟨_, ⟨_, d.add e, rfl⟩, (a.mono (abs_add_le ..)).trans_eq (map_add ..)⟩
    · rintro c x _ ⟨D,d,rfl⟩
      refine ⟨_, d.smul c, ?_⟩
      rw [abs_smul, map_smul, Rat.smul_def, Rat.cast_abs]
      rfl
  obtain ⟨p,hp⟩ := exists_onQ
  have small (x) : p (Square.sq ℚ x) ≤ a.q x := by
    obtain ⟨D,d,n⟩ := lift_nonnegative h x
    exact (hp _).1 ⟨D,d.squareLift,by rw [abs_of_nonneg n,a.q_lift h d]⟩
  obtain ⟨b,hb,e⟩ := extend a.q p small
  have w : ∃ p, Gamma a p := ⟨b,fun x => (e x).symm ▸ hp x,hb⟩
  rw [gamma, dite_eq_left w]
  exact w.choose_spec

public theorem continuous_gamma (h : Trop.ManyUnits k R) : Continuous (gamma a) :=
  Seminorm.continuous_of_le (q := normSeminorm ..) continuous_norm (gamma_spec a h).norm

end OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier
