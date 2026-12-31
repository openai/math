module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.EnergyCrop
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Flows
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Delta along a segment

Derivative and integral for fees in a Crop.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Crop.Honest

open AG Filter Topology

variable {R : Roster} {S : Shape R} {O : Layer S} {M : Farm O} {C : M.Crop}
  (h : C.Honest) (t : ℝ) (L : EPicR M.special.gd) (a b e : VDivR M.param) (y : ℝ)

include h

lemma hasDerivAt_delta :
    HasDerivAt (fun z : ℝ => C.delta t L a (b + z • e))
      (∑ i, t * (C.row i).eval e * C.load (L - M.cl (b + y • e)) i) y := by
  let d (z : ℝ) := b + z • e
  let F (z : ℝ) := L - M.cl (d z)
  let I := Finset.range (C.dim + 1)
  let g (z : ℝ) := (∑ k ∈ I, ∑ i,
    t * (C.row i).eval e * C.mass
      (List.replicate (C.dim - k) (F y) ++ List.replicate k (F z)) i)
    / (C.dim + 1 : ℝ)
  have hg : Continuous g := by
    refine Continuous.div_const (continuous_finsetSum I fun k _ =>
      continuous_finsetSum _ fun i _ => continuous_const.mul ?_) _
    have p : Pattern F :=
      .sub (.const _) ((Pattern.add (.const b) (.smul (.const e) continuous_id)).map _)
    let fs := List.replicate (C.dim - k) (fun _ => F y) ++ List.replicate k F
    have ps : ∀ f ∈ fs, Pattern f := by
      simp only [fs,List.mem_append,List.mem_replicate]
      rintro _ (⟨-,rfl⟩|⟨-,rfl⟩)
      exact .const _
      exact p
    simpa only [fs,List.map_append,List.map_replicate] using h.continuous_mass fs ps i
  have hp : (C.dim:ℝ) + 1 ≠ 0 := by positivity
  have gy : g y = ∑ i, t * (C.row i).eval e * C.load (F y) i := by
    unfold g
    rw [div_eq_iff hp, mul_comm]
    have hi : (C.dim:ℝ) + 1 = I.card := by simp [I]
    rw [hi, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    simp only [← List.replicate_add, Nat.sub_add_cancel hk',load]
  rw [hasDerivAt_iff_tendsto_slope, ←gy]
  apply (hg.continuousWithinAt (s := {y}ᶜ) (x := y)).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [slope_def_field]
  change g z = (C.delta t L a (d z) - C.delta t L a (d y)) / (z-y)
  rw [eq_div_iff (sub_ne_zero.mpr hz), ←h.delta_trans t L a (d y), add_sub_cancel_left]
  unfold g
  rw [div_mul_eq_mul_div, delta,Finset.sum_mul]
  congr 1
  have sub : d z - d y = (z-y) • e := by simp [d,sub_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sub,map_smul,smul_eq_mul]
  unfold F
  ring

lemma delta_segment :
    C.delta t L b (b+y • e) =
      ∫ z in (0:ℝ)..y, ∑ i, t * (C.row i).eval e * C.load (L-M.cl (b + z • e)) i := by
  have hc : Continuous (fun z : ℝ =>
      ∑ i, t * (C.row i).eval e * C.load (L-M.cl (b + z • e)) i) := by
    refine continuous_finsetSum _ fun i _ => continuous_const.mul (h.continuous_load ?_ i)
    exact .sub (.const _) ((Pattern.add (.const b) (.smul (.const e) continuous_id)).map _)
  simpa only [zero_smul, add_zero, h.delta_self, sub_zero] using
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ => h.hasDerivAt_delta t L b b e z)
      (hc.intervalIntegrable 0 y)).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Crop.Honest
