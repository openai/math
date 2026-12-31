module

public import OAI.NumberTheory.Langlands.LMS.AggregateAPI
public import OAI.NumberTheory.Langlands.LMS.Sections
public import OAI.NumberTheory.Langlands.LMS.Binary
import OAI.NumberTheory.Langlands.LMS.Pool.PoolCreation
import OAI.NumberTheory.Langlands.LMS.Pool.Pt.PoolSystem
import OAI.NumberTheory.Langlands.LMS.Host
import OAI.NumberTheory.Langlands.LMS.Disintegration.Rank
import OAI.NumberTheory.Langlands.LMS.Grading
import OAI.NumberTheory.Langlands.LMS.Rel
import OAI.NumberTheory.Langlands.LMS.Determine
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.BTIntervalCompleteness

/-!
# Closures for aggregation API
-/

public section

namespace OAI.NumberTheory.Langlands.LMS

open MeasureTheory Filter

universe u v

private theorem binary_measure :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ),
      ∀ ⦃a⦄ ⦃f : Bool → ℝ⦄, Average μ a f → a = (f false + f true) / 2 := by
  let μ : Measure Bool := (2⁻¹ : ENNReal) • (Measure.dirac false + Measure.dirac true)
  have : IsProbabilityMeasure μ := ⟨by
    simp only [μ, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul,
      one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by finiteness)⟩
  refine ⟨μ, inferInstance, ?_⟩
  intro a f h
  rw [← h.integral_eq, integral_smul_measure, integral_add_measure .of_finite .of_finite,
    integral_dirac, integral_dirac, smul_eq_mul]
  norm_num
  ring

private theorem binary_aux [HaveAggregation.{u,0}]
    {C : Ac.{u}} [Tensor C] [Rows C] (L : Bool → LMS C) :
    ∃ P, Nonempty (Binary (L false) (L true) P) := by
  obtain ⟨μ, _, avg⟩ := binary_measure
  have inputs : AggregateInputs μ L (fun _ _ => True) := {
    zero _ := trivial
    shift _ _ := trivial
    act _ _ _ := trivial
    sum _ _ _ _ _ := trivial
    mul _ _ := trivial
    integrable_dist_sq _ _ := .of_finite
  }
  obtain ⟨P, d, hd⟩ := exists_aggregate.{u,0} inputs
  let two {A} (x : L false A) (y : L true A) : (i : Bool) → L i A
    | false => x
    | true => y
  let pair {A} (x : L false A) (y : L true A) := d.lift (two x y)
  have p {A} (x : L false A) (y : L true A) : d.Rel (pair x y) (two x y) :=
    (hd trivial).rel_lift
  clear_value pair
  have eq {A} {z : P A} {f : ∀ i, L i A} (h : d.Rel z f) : z = pair (f false) (f true) :=
    (h.eq_iff (p ..)).mpr (.of_forall (by intro i; cases i <;> rfl))
  exact ⟨P, ⟨{
    pair := pair
    onto z := ⟨_, _, (eq (d.rel_rep z)).symm⟩
    dist_sq x y x' y' := avg ((p x y).avg_dist_sq (p x' y'))
    rk_pair x y := avg (p x y).avg_rk
    zero A := eq (d.rel_zero A)
    shift_pair x y t := eq ((p x y).shift t)
    act_pair e x y := eq ((p x y).act e)
    sum_pair h x y x' y' := eq ((p x y).sum (p x' y') h)
    mul_pair x y x' y' := eq ((p x y).mul (p x' y'))
    sup_pair x y x' y' := eq ((p x y).sup (p x' y'))
    inf_pair x y x' y' := eq ((p x y).inf (p x' y'))
    interp_pair x y x' y' t := eq ((p x y).interp (p x' y') t)
  }⟩⟩

private theorem binary_proof [HaveAggregation.{u,0}] : HaveBinary.{u} :=
  ⟨fun S T => binary_aux (Bool.rec S T)⟩

instance haveAggregation : HaveAggregation.{u,v} := by
  constructor
  intro C _ _ Ω _ μ _ L P h
  have := familyTheory.{max u v,v}
  obtain ⟨G, hg⟩ := Pool.create h
  have hc (A) : CAT0 (G.Pt A) := by
    have := BTMetric.rankCC (G.Pt A)
    exact BT.cat _
  obtain ⟨S, d, hd⟩ := Pool.Pt.realize G (fun i {_ _} h => (L i).proj_sum h) hc
  exact ⟨S, d, fun hf => hd (hg hf)⟩

instance haveBinary : HaveBinary.{u} := binary_proof

instance haveSections : HaveSections.{u,v} := by
  have := relTheory.{max u v}
  exact sections_proof

end OAI.NumberTheory.Langlands.LMS
