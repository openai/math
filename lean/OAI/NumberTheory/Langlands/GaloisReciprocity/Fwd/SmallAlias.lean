module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Sparse alias close to the identity

Represent 1 − X with small coefficients on a stride. Use a triangular step A,
advancing powers with spectrum ξ. Solve at A; then get the identity on ξ.
At ξ=(1,...,1), this is precisely the jet argument: the power-k reading in
coordinate i is (kt)^i with t inverse stride.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
namespace SmallAlias

open Matrix Filter
open scoped Topology

variable {n : ℕ}

abbrev Space (n : ℕ) := Fin n → ℂ

def jet (x : ℂ) : Space n := fun i => x ^ i.val

def A (t : ℂ) (ξ : Space n) := Matrix.of fun i j : Fin n =>
  if j = i then ξ i else t ^ (i.val - j.val) * i.val.choose j.val

lemma tri (t : ℂ) (ξ : Space n) :
    BlockTriangular (A t ξ) OrderDual.toDual := by
  intro i j h
  change i < j at h
  simp [A, h.ne', Nat.choose_eq_zero_of_lt h]

lemma diagonal (t : ℂ) (ξ : Space n) (k : ℕ) (i : Fin n) :
    (A t ξ ^ k) i i = ξ i ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_apply, Fintype.sum_eq_single i, ih]
    · simp [A, pow_succ]
    intro j h
    rcases h.lt_or_gt with h | h
    · rw [tri t ξ h, mul_zero]
    · rw [(tri t ξ).pow k h, zero_mul]

lemma step (x t : ℂ) : A t (1 : Space n) *ᵥ jet x = jet (x + t) := by
  ext i
  rw [mulVec, dotProduct, jet, add_pow,
    Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt i.isLt)),
    ← Fin.sum_univ_eq_sum_range]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [A, jet, of_apply]
    split
    · subst j; simp
    · ring
  intro j _ hj
  simp [Nat.choose_eq_zero_of_lt (by simpa using hj : i.val < j)]

def reading (t : ℂ) (ξ : Space n) (k : ℕ) :=
  A t ξ ^ k *ᵥ jet 0

lemma at_one (t : ℂ) (k : ℕ) : reading t (1 : Space n) k = jet (k * t) := by
  unfold reading
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, step, Nat.cast_succ, add_mul, one_mul]

variable (J : ℕ)

def t := (J : ℂ)⁻¹
def k (i : Fin n) := (i.val + 1) * J
def B (ξ : Space n) := Matrix.of fun i j : Fin n => reading (t J) ξ (k J j) i
def c (ξ : Space n) :=
  (B J ξ)⁻¹ *ᵥ (jet 0 - reading (t J) ξ 1)

lemma relation (ξ : Space n) (h : (B J ξ).det ≠ 0) (i : Fin n) :
    1 - ξ i = ∑ j, c J ξ j * ξ i ^ k J j := by
  have eq := mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h)
  let X := A (t J) ξ
  let Z := 1 - X - ∑ j, c J ξ j • X ^ k J j
  have com : Commute Z X :=
    ((Commute.one_left X).sub_left (.refl _)).sub_left
      (.sum_left _ _ _ fun _ _ => ((Commute.refl X).pow_left _).smul_left _)
  have zero : Z *ᵥ jet 0 = 0 := by
    simp only [Z, sub_mulVec, one_mulVec, sum_mulVec, smul_mulVec, sub_eq_zero]
    have eq' : jet 0 - X *ᵥ jet 0 = B J ξ *ᵥ c J ξ := by
      rw [c, mulVec_mulVec, eq, one_mulVec, reading, pow_one]
    rw [eq']
    ext i
    simp [B, reading, mulVec, dotProduct, X, mul_comm]
  have zB : Z * B J ξ = 0 := by
    refine ext_col fun j => ?_
    change Z *ᵥ X ^ k J j *ᵥ jet 0 = 0
    rw [mulVec_mulVec, (com.pow_right _).eq, ← mulVec_mulVec, zero, mulVec_zero]

  have z : Z = 0 := by rw [← mul_one Z, ← eq, ← mul_assoc, zB, zero_mul]
  have d : X i i = ξ i := by simp [X, A]
  have : Z i i = 0 := by rw [z]; rfl
  simpa [Z, d, X, Matrix.sum_apply, diagonal, sub_eq_zero] using this

def V (n : ℕ) := (vandermonde (fun i : Fin n => (i.val : ℂ) + 1))ᵀ

lemma regular (n : ℕ) : (V n).det ≠ 0 := by
  rw [V, det_transpose, det_vandermonde_ne_zero_iff]
  intro i j h
  simpa [Fin.ext_iff] using h

lemma fixed (h : 0 < J) : B J (1 : Space n) = V n := by
  have nz : (J : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  ext i j
  simp [V, B, at_one, k, t, jet, nz]

lemma tiny (n : ℕ) : Tendsto (fun J => c J (1 : Space n)) atTop (𝓝 0) := by
  have ht : Tendsto t atTop (𝓝 0) := by
    unfold t
    simpa using tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℂ)
  have q : Continuous (fun z => (V n)⁻¹ *ᵥ (jet 0 - jet z)) := by
    unfold jet; fun_prop
  have l := (q.tendsto 0).comp ht
  rw [sub_self, mulVec_zero] at l
  refine l.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with J h
  simp [c, fixed _ h, at_one]

lemma near {ε : ℝ} (hJ : 0 < J) (he : ‖c J (1 : Space n)‖ < ε) :
    ∀ᶠ ξ : Space n in 𝓝 1,
      (B J ξ).det ≠ 0 ∧ ‖c J ξ‖ < ε := by
  have a : Continuous (A (n := n) (t J)) := by
    refine continuous_matrix fun i j => ?_
    simp only [A, of_apply]
    by_cases g : j = i <;> simp [g, continuous_apply, continuous_const]
  have e (i) : Continuous (fun ξ : Space n => reading (t J) ξ i) :=
    (a.pow _).matrix_mulVec continuous_const
  have b : Continuous (B (n := n) J) :=
    continuous_matrix fun i _ => (continuous_apply i).comp (e _)
  have nz : (B J (1 : Space n)).det ≠ 0 := by rw [fixed _ hJ]; exact regular _
  have bi : ContinuousAt (fun ξ => (B J ξ)⁻¹) (1 : Space n) :=
    (continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ nz)).comp
      b.continuousAt
  have f : ContinuousAt (c J) (1 : Space n) :=
    (continuous_fst.matrix_mulVec continuous_snd).continuousAt.comp
      (bi.prodMk_nhds ((continuous_const.sub (e 1)).continuousAt))
  exact (b.matrix_det.continuousAt.eventually_ne nz).and (f.norm.eventually (gt_mem_nhds he))

end SmallAlias

open SmallAlias Filter

/-- Represent a first difference by small translates. The powers can be chosen uniformly
over spectra sufficiently close to 1; in particular the number of terms is independent
even of the desired error. -/
public theorem small_alias (n : ℕ) :
    ∃ L : ℕ, ∀ ε : ℝ, 0 < ε → ∃ k : Fin L → ℕ, (∀ t, 0 < k t) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ ξ : Fin n → ℂ, (∀ i, ‖ξ i - 1‖ < δ) →
        ∃ c : Fin L → ℂ, (∀ t, ‖c t‖ ≤ ε) ∧
          ∀ i, 1 - ξ i = ∑ t, c t * ξ i ^ k t := by
  refine ⟨n, fun ε he => ?_⟩
  obtain ⟨J, hJ, g⟩ := ((eventually_gt_atTop 0).and ((tiny n).norm.eventually
    (gt_mem_nhds (by simpa using he : ‖(0 : Space n)‖ < ε)))).exists
  obtain ⟨δ, hd, h⟩ := Metric.eventually_nhds_iff.mp (near J hJ g)
  refine ⟨k J, fun i => Nat.mul_pos (Nat.succ_pos _) hJ, δ, hd, fun ξ hx => ?_⟩
  obtain ⟨ha, hb⟩ := h (y := ξ) (by rw [dist_eq_norm]; exact (pi_norm_lt_iff hd).mpr hx)
  exact ⟨_, fun i => ((pi_norm_lt_iff he).mp hb i).le, relation _ _ ha⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
