module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.TwoPlaceSampling
public import OAI.Analysis.TensorNorm

/-!
# Operator norm tails for Laurent rows

At fixed radii, logarithmic tail bounds control both the specialized
matrix and a right inverse uniformly over phase choices. These estimates
permit comparison estimates after removing sets of arbitrarily small
mass.
-/

public noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling

open Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel Places ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue PlaceComparison Real Classical
open scoped Matrix.Norms.L2Operator

variable {J X Y : Type} [Fintype J] [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

/-- One bill covers all entries, using an exponent box. -/
lemma pool_entries {Ω : Type*} (p : ExpectationSpace Ω)
    (σ : Ω → ℂ →+* ℂ) (a : AbsoluteValue ℂ ℝ)
    (hσ : ∀ x c, a (σ x c) = (p.loc x).abv c)
    (w : J → ℝ) (M : Matrix X Y (Laurent J)) :
    ∃ B, p.LogBounded B ∧ ∀ x (z : J → ℂˣ), (∀ k, a (z k) = exp (w k)) →
      ∀ i j, a (Laurent.run (σ x) z M i j) ≤ exp (B x) := by
  obtain ⟨d, hd⟩ := Laurent.exists_box_family (fun t : X × Y => M t.1 t.2)
  let s := Laurent.box J d
  have card : 0 < s.card := by rw [Laurent.card_box]; positivity
  have : Nonempty ↥s := (Finset.card_pos.mp card).to_subtype
  let A : X × Y × ↥s → ℂ := fun t => (M t.1 t.2.1).coeff t.2.2.val
  let r := fun e : J → ℤ => ∏ k, exp (w k) ^ e k
  refine ⟨_, (p.logBounded_const (log (∑ e ∈ s, r e))).add (.lmax A), ?_⟩
  intro x z hz i j
  rw [Laurent.run_apply, Laurent.eval_eq_sum _ _ _ (hd (i,j)), exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.le_exp_log _) (exp_nonneg _))
  rw [Finset.sum_mul]
  refine (a.sum_le ..).trans (Finset.sum_le_sum fun e he => ?_)
  rw [map_mul, hσ, Laurent.abv_powz]
  simp only [hz]
  exact mul_le_mul_of_nonneg_left
    ((p.loc x).le_exp_lmax A (i,j,⟨e,he⟩))
    (Finset.prod_nonneg fun _ _ => by positivity)

variable {p : ℕ} [Fact p.Prime] [HasFullValueGroup] {u : LocalPriceExtension p} {v : Profile} {t : ℝ}

section
variable {μ : Law} (b : JointMean μ v t) (w : J → ℝ)

omit [HasFullValueGroup] in
private lemma op [DecidableEq Y] (M : Matrix X Y (Laurent J)) :
    ∃ B, (expectationSpace b).LogBounded B ∧ ∀ (x : Sample v t) (z : ComplexPhase w),
      ‖Laurent.run x.σ.toAlgHom.toRingHom z.val M‖ ≤ exp (B x) := by
  obtain ⟨B,hb,h⟩ := pool_entries (expectationSpace b) (fun x => x.σ.toAlgHom.toRingHom)
    (IsAbsoluteValue.toAbsoluteValue norm) (fun _ _ => rfl) w M
  refine ⟨_, ((expectationSpace b).logBounded_const (log (Fintype.card X * Fintype.card Y))).add hb,
    fun x z => ?_⟩
  rw [exp_add, exp_log (by positivity)]
  exact Matrix.l2_opNorm_le_of_entry _ (h x _ z.radius)

omit [HasFullValueGroup] in
lemma bill [DecidableEq X] (r : Row J X) :
    ∃ B, (expectationSpace b).LogBounded B ∧ (∀ x, 0 ≤ B x) ∧
      ∀ (x : Sample v t) (z : ComplexPhase w),
        let M := (r.eval x.σ.toAlgHom.toRingHom z.val).mat
        ‖M‖ ≤ exp (B x) ∧ ∃ N, M * N = (1 : Matrix X X ℂ) ∧ ‖N‖ ≤ exp (B x) := by
  obtain ⟨R,e⟩ := r.surj.exists_inverse
  obtain ⟨A,ha,h⟩ := op b w r.mat
  obtain ⟨C,hc,k⟩ := op b w R
  refine ⟨_, (ha.max hc).max .zero, fun _ => le_max_right _ _, fun x z => ?_⟩
  exact ⟨(h x z).trans (exp_le_exp.mpr (le_max_of_le_left (le_max_left _ _))),
    _, (Laurent.run_mul ..).symm.trans (by rw [e, Laurent.run_one]),
    (k x z).trans (exp_le_exp.mpr (le_max_of_le_left (le_max_right _ _)))⟩

end

lemma billₚ {μ : ProductFormula.Law p} (b : PadicJointMean μ u v t) (w : J → ℝ) [DecidableEq X] (r : Row J X) :
    ∃ B, (padicExpectationSpace b).LogBounded B ∧ (∀ x, 0 ≤ B x) ∧
      ∀ (x : PadicSample u v t) (z : PadicPhase u w),
        let M := (r.eval x.π z.val).mat
        EntrywiseNormBound M (exp (B x)) ∧ ∃ N, M * N = (1 : Matrix X X ℂ) ∧ EntrywiseNormBound N (exp (B x)) := by
  obtain ⟨R,e⟩ := r.surj.exists_inverse
  obtain ⟨A,ha,h⟩ := pool_entries (padicExpectationSpace b) (·.π) ν PadicSample.norm_π w r.mat
  obtain ⟨C,hc,k⟩ := pool_entries (padicExpectationSpace b) (·.π) ν PadicSample.norm_π w R
  refine ⟨_, (ha.max hc).max .zero, fun _ => le_max_right _ _, fun x z => ?_⟩
  refine ⟨⟨exp_nonneg _, fun i j => (h x _ z.radius i j).trans ?_⟩,
    Laurent.run _ z.val R, (Laurent.run_mul ..).symm.trans (by rw [e, Laurent.run_one]),
    exp_nonneg _, fun i j => (k x _ z.radius i j).trans ?_⟩
  · exact exp_le_exp.mpr (le_max_of_le_left (le_max_left _ _))
  · exact exp_le_exp.mpr (le_max_of_le_left (le_max_right _ _))

end OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling
