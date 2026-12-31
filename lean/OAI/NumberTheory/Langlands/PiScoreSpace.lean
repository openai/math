module

public import OAI.NumberTheory.Langlands.PiScoreLaw
public import OAI.NumberTheory.Langlands.ScoreSpace
import OAI.NumberTheory.Langlands.RankedMoments
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Metric on product score space
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {ι : Type*} {L : ι → Type*} [∀ i, CompleteLattice (L i)]
  [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]

namespace Score

variable [Fintype ι] {F G : Score (∀ i, L i)}

theorem pair_self_eq_sum (hF : F.L2) :
    F.pair F = ∑ i, (F.coord i).pair (F.coord i) := by
  simp only [pair_self_eq_integral, F.law_eq_sum]
  exact MeasureTheory.integral_finsetSum_measure fun i _ => F.l2_iff_coord.mp hF i

theorem pair_eq_sum (hF : F.L2) (hG : G.L2) :
    F.pair G = ∑ i, (F.coord i).pair (G.coord i) := by
  have h := pair_self_eq_sum (hF.add hG)
  have h' (i : ι) := add_pair_self (F.l2_iff_coord.mp hF i) (G.l2_iff_coord.mp hG i)
  simp only [coord_add, h', Finset.sum_add_distrib, ← Finset.mul_sum] at h
  rw [add_pair_self hF hG, pair_self_eq_sum hF, pair_self_eq_sum hG] at h
  exact mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0) (add_left_cancel h)

theorem d2_sq_eq_sum (hF : F.L2) (hG : G.L2) :
    F.d2 G ^ 2 = ∑ i, (F.coord i).d2 (G.coord i) ^ 2 := by
  rw [d2_sq hF hG, pair_eq_sum hF hF, pair_eq_sum hG hG, pair_eq_sum hF hG,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    (d2_sq (F.l2_iff_coord.mp hF i) (G.l2_iff_coord.mp hG i)).symm

end Score

namespace Score2

section

variable [Finite ι] (F G : Score2 (∀ i, L i)) (i : ι)

@[simp] theorem coord_sup : (F ⊔ G).coord i = F.coord i ⊔ G.coord i := rfl

@[simp] theorem coord_inf : (F ⊓ G).coord i = F.coord i ⊓ G.coord i := rfl

@[simp] theorem coord_constant (c : ℝ) :
    (constant c : Score2 (∀ i, L i)).coord i = constant c :=
  toScore_injective (Score.coord_constant ..)

@[simp] theorem coord_zero :
    (0 : Score2 (∀ i, L i)).coord i = 0 := coord_constant ..

@[simp] theorem coord_ind (x : ∀ i, L i) :
    (ind x).coord i = ind (x i) := toScore_injective (Score.coord_ind ..)

@[simp] theorem coord_scale (t : ℝ) :
    (F.scale t).coord i = (F.coord i).scale t :=
  toScore_injective (Score.coord_scale ..)

@[simp] theorem coord_addConst (t : ℝ) :
    (F.addConst t).coord i = (F.coord i).addConst t :=
  toScore_injective (Score.coord_addConst ..)

@[simp] theorem coord_add :
    (F + G).coord i = F.coord i + G.coord i := toScore_injective (Score.coord_add ..)

end

theorem dist_sq_eq_sum [Fintype ι] (F G : Score2 (∀ i, L i)) :
    dist F G ^ 2 = ∑ i, dist (F.coord i) (G.coord i) ^ 2 :=
  Score.d2_sq_eq_sum F.l2 G.l2

theorem dist_pi_sq [Fintype ι] (f g : ∀ i, Score2 (L i)) :
    dist (pi f) (pi g) ^ 2 = ∑ i, dist (f i) (g i) ^ 2 := dist_sq_eq_sum ..

theorem dist_coord_le [Finite ι] (F G : Score2 (∀ i, L i)) (i : ι) :
    dist (F.coord i) (G.coord i) ≤ dist F G := by
  cases nonempty_fintype ι
  apply le_of_sq_le_sq _ dist_nonneg
  rw [dist_sq_eq_sum]
  exact Finset.single_le_sum (f := fun j => dist (F.coord j) (G.coord j) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem continuous_coord [Finite ι] (i : ι) : Continuous (coord (L := L) i) :=
  LipschitzWith.continuous <| LipschitzWith.of_dist_le_mul (K := 1) (fun F G => by
    rw [NNReal.coe_one, one_mul]
    exact dist_coord_le ..)

theorem continuous_pi [Finite ι] : Continuous (pi (L := L)) := by
  cases nonempty_fintype ι
  rw [continuous_iff_continuousAt]
  intro f
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hu : Continuous fun g => dist (pi g) (pi f) := by
    have : Continuous fun (g : ∀ i, Score2 (L i)) =>
        Real.sqrt (∑ i, dist (g i) (f i) ^ 2) := by fun_prop
    simpa only [← dist_pi_sq, Real.sqrt_sq dist_nonneg] using this
  simpa only [dist_self] using hu.tendsto f

end Score2

end OAI.NumberTheory.Langlands
