module

public import OAI.NumberTheory.Langlands.WeightMoments
public import OAI.NumberTheory.Langlands.QuatStr.Rank
public import OAI.NumberTheory.Langlands.HeckeLFunctions.WeightBasic
public import OAI.NumberTheory.Langlands.ProjectiveTensorConvergence

/-!
# Two tensor actions lifting left and right shifts of matching profiles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Patina

open TimeGroup CompactlySupported Filter Topology InnerProductSpace _root_.MeasureTheory
open scoped PTensor

attribute [local instance low] InnerProductSpace.complexToReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (H : Harmonic G)

local notation "Fib" => H ⊗π[ℝ] H
local notation "Z" => TimeGroup G
local notation "F" z:max => (ContinuousLinearMap.restrictScalars ℝ (H.pull z))
local notation "π" => crossProj H.quat

def west (z : Z) : Fib →L[ℝ] Fib :=
  PTensor.map ((scale z) • F (z⁻¹)) (.id _ _)

def east (z : Z) : Fib →L[ℝ] Fib :=
  PTensor.map (.id _ _) (F z)

omit [IsTopologicalGroup G] in
lemma inner_left (z : Z) (x y : H) :
    ⟪scale z • H.pull z⁻¹ x, y⟫_ℝ = ⟪x, H.pull z y⟫_ℝ := by
  rw [real_inner_smul_left, ← H.real_inner_pull z,
    ← ContinuousLinearMap.comp_apply, ← H.pull_mul]
  simp

omit [IsTopologicalGroup G] in
lemma proj_east (z : Z) (t : Fib) (x : H) :
    π (east H z t) x = H.pull z (π t x) := by
  induction t with
  | closed => apply isClosed_eq <;> fun_prop
  | add t u ht hu => simp [ht, hu]
  | tmul a b =>
    change _ = (F z) (π _ x)
    rw [east, PTensor.map_tmul, crossProj_tmul, crossProj_tmul,
      QuatStr.proj_rankOne_sum, QuatStr.proj_rankOne_sum]
    simp only [smul_apply, sum_apply, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [rankOne_apply, rankOne_apply, map_smul]
    exact congrArg (_ • ·) (H.commutes_pull z q b).symm

omit [IsTopologicalGroup G] in
lemma proj_west (z : Z) (t : Fib) (x : H) :
    π (west H z t) x = π t (H.pull z x) := by
  induction t with
  | closed => apply isClosed_eq <;> fun_prop
  | add t u ht hu => simp [ht, hu]
  | tmul a b =>
    rw [west, PTensor.map_tmul, crossProj_tmul, crossProj_tmul,
      QuatStr.proj_rankOne_sum, QuatStr.proj_rankOne_sum]
    simp only [smul_apply, sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [rankOne_apply, rankOne_apply, map_smul, ← H.commutes_pull]
    simp [inner_left]

omit [IsTopologicalGroup G] in
private lemma b_pull (z : Z) :
    ‖F z‖ ≤ Real.exp (z.1.toAdd / 2) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le (fun _ => (H.norm_pull _ _).le)

lemma cont_east (t : Fib) : Continuous fun z => east H z t := by
  rw [continuous_iff_continuousAt]
  intro z
  apply PTensor.tendsto_map _ _ _ _ t
  · exact fun _ => tendsto_const_nhds
  · exact fun y => (H.continuous_pull y).continuousAt
  · exact ⟨_, Eventually.of_forall fun _ => le_rfl⟩
  · let f (x : Z) := Real.exp (x.1.toAdd / 2)
    have : Continuous f := by fun_prop
    refine ⟨f z+1, ?_⟩
    filter_upwards [this.continuousAt.eventually (gt_mem_nhds (lt_add_one (f z)))] with y hy
    exact (b_pull H _).trans hy.le

lemma cont_west (t : Fib) : Continuous fun z => west H z t := by
  rw [continuous_iff_continuousAt]
  intro z
  apply PTensor.tendsto_map _ _ _ _ t
  · intro x
    have : Continuous fun z => scale z • H.pull z⁻¹ x :=
      (by fun_prop : Continuous (scale (G := G))).smul ((H.continuous_pull x).comp continuous_inv)
    exact this.continuousAt
  · exact fun _ => tendsto_const_nhds
  · let f (x : Z) := ‖scale x‖ * Real.exp ((x⁻¹).1.toAdd / 2)
    have : Continuous f := by fun_prop
    refine ⟨f z+1, ?_⟩
    filter_upwards [this.continuousAt.eventually (gt_mem_nhds (lt_add_one (f z)))] with y hy
    rw [norm_smul]
    exact le_trans (mul_le_mul_of_nonneg_left (b_pull H _) (norm_nonneg _)) hy.le
  · exact ⟨_, Eventually.of_forall fun _ => le_rfl⟩

omit [IsTopologicalGroup G] in
lemma west_one (t : Fib) : west H 1 t = t := by
  unfold west
  rw [scale_one, one_smul, inv_one, H.pull_one]
  exact DFunLike.congr_fun (PTensor.map_id ℝ H H) t

end OAI.NumberTheory.Langlands.HeckeLFunctions.Patina
