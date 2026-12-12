module

public import OAI.NumberTheory.Transcendence.Modularity.Classicality.CriterionVertical
import OAI.NumberTheory.Transcendence.Modularity.Classicality.DetectionBase

/-!
# Affine substitutions preserve anomaly
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open UpperHalfPlane ModularForm MixedTate.Modular
open scoped MatrixGroups

namespace Classicality
open EisensteinSeries CongruenceSubgroup

namespace Rigidity
open Filter

open LaurentSeries

def phase (b : ℚ) : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * b)) (Complex.exp_ne_zero _)

@[simp] theorem phase_zero : phase 0 = 1 := by ext; simp [phase]

variable (r : ℕ+) (b : ℚ)

/-- Substitute q ↦ exp(2πib) q^r. -/
def shift : LField →ₐ[ℂ] LField :=
  (expand r).comp (rescale (phase b))

theorem shift_one (x : LField) : shift 1 b x = rescale (phase b) x := by simp [shift]

theorem shift_zero (x : LField) : shift r 0 x = expand r x := by simp [shift]

private def gm : GL (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![r,b;0,1] (by simp)

private def gr : GL (Fin 2) ℝ := (gm r b).map (Rat.castHom ℝ)

private theorem matrix : (gr r b).val = !![(r:ℝ),b;0,1] := by
  ext i j
  change ((!![(r:ℚ),b;0,1] i j : ℚ) : ℝ) = _
  fin_cases i <;> fin_cases j <;> simp

private theorem transform (z : ℍ) :
    ((gr r b • z : ℍ) : ℂ) = ((r : ℚ) : ℂ) * z + b := by
  rw [coe_smul_of_det_pos]
  · simp [num, denom, matrix]
  · change 0 < (gr r b).val.det
    rw [matrix]; simp

private def pull (f : QFunc) : QFunc :=
  ⟨f.val ∘ (gr r b • ·), by
    simpa using! (Width.expansion_affine f.property r (by positivity) b _ (transform r b)).width⟩

private theorem shift_unfold (f : QFunc) :
    shift r b (unfoldQ f) = unfoldQ (pull r b f) := by
  change expand r (rescale _ (qSeries 1 f.val : LField)) = _
  rw [rescale_coe, expand_coe]
  apply congrArg embed
  change _ = qSeries 1 (f.val ∘ (gr r b • ·))
  ext n
  rw [PowerSeries.coeff_expand, PowerSeries.coeff_rescale, coeff_qSeries, coeff_qSeries,
    (Width.expansion_affine f.property r (by positivity) b _ (transform r b)).Q_eq]
  simp only [Nat.cast_one, div_one]
  split
  next h =>
    rw [← Nat.cast_div h (by positivity), mul_comm]
    congr 1
    simp [phase, ← Complex.exp_nat_mul]
    ring_nf
  next h =>
    have : Q (n/r) f.val = 0 := by
      by_contra ne
      obtain ⟨i,hi⟩ := Width.support f.property ne
      rw [Nat.cast_one, div_one, div_eq_iff (by positivity), mul_comm] at hi
      exact h ⟨i, by exact_mod_cast hi⟩
    rw [this, zero_mul]

private def Compat (N : ℕ) : Prop :=
  ∀ γ ∈ Γ(N), ∀ z : ℍ, ∃ δ : SL(2, ℤ),
    gr r b • γ • z = δ • gr r b • z ∧
    denom δ (gr r b • z : ℍ) = denom γ z ∧ (δ 1 0 : ℂ) * r = γ 1 0

private theorem eventually_compat :
    ∀ᶠ n : ℕ in atTop, Compat r b n.factorial := by
  obtain ⟨M,hM,le⟩ := (show IsCongruenceSubgroup ⊤ from ⟨1, one_ne_zero, le_top⟩).conjGL
    (gm r b)
  filter_upwards [eventually_ge_atTop M] with n hn γ hγ z
  obtain ⟨δ,-,eq⟩ := mem_conjGL.mp (le (gamma_le (Nat.dvd_factorial (by lia) hn) hγ))
  have eq' : (δ : GL (Fin 2) ℝ) * gr r b = gr r b * γ := by
    rw [eq, gr, inv_mul_cancel_right]
  have entry (i) := congrArg (fun g : GL (Fin 2) ℝ => (g 1 i : ℂ)) eq'
  have a : (δ 1 0 : ℂ) * r = γ 1 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, matrix] using entry 0
  have d : (δ 1 0 : ℂ) * b + δ 1 1 = γ 1 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, matrix] using entry 1
  refine ⟨δ, ?_, ?_, a⟩
  · simpa [mul_smul] using congrArg (· • z) eq'.symm
  · simp [denom, transform, ← a, ← d]
    ring

theorem vertical_shift :
    ∀ᶠ n : ℕ in atTop, ∀ D, Vertical n.factorial D →
      D (shift r b (embed qa)) = 0 ∧
      D (shift r b (embed qd)) = 0 ∧
      (r : ℂ) • D (shift r b (embed qe)) = 1 := by
  filter_upwards [eventually_compat r b] with n hn D hD
  have go (k) (f : QFunc) (h : Cov 1 k f.val) :
      D (shift r b (embed (seriesHom 1 f))) = 0 := by
    change D (shift _ _ (unfoldQ f)) = _
    rw [shift_unfold]
    refine hD.2 k _ (fun γ hγ z => ?_)
    obtain ⟨δ,u,v,-⟩ := hn γ hγ z
    change f.val (gr _ _ • γ • z) = _
    rw [u, h δ (by rw [Gamma_one_top]; trivial), v]
    rfl
  rw [← series_anA, ← series_anD]
  refine ⟨go 4 _ (pure_cov (pure_full E₄)), go 12 _ (pure_cov
    (pure_full (CuspForm.discriminant : ModularForm 𝒮ℒ 12))), ?_⟩
  change _ • D (shift _ _ (unfoldQ anE)) = _
  rw [shift_unfold, ← hD.1]
  change _ = D (unfoldQ anE)
  rw [← sub_eq_zero, ← D.map_smul, ← map_smul, ← map_sub, ← map_sub]
  refine hD.2 2 _ (fun γ hγ z => ?_)
  obtain ⟨δ,u,v,w⟩ := hn γ hγ z
  change _ * E2 (_ • _) - E2 _ = _ * (_ * E2 (_ • _) - E2 _)
  rw [u, E2_smul, E2_smul γ, v, ← w]
  ring

end Rigidity
end Classicality
end OAI.NumberTheory.Transcendence.Modularity
