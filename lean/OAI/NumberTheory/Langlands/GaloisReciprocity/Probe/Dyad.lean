module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.Hue
public import OAI.Probability.Langlands.Herm.HermitianSpace
public import OAI.Analysis.Langlands.Age.Tuned

/-!
# Hermitian signed projector
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

open Analysis.Langlands Probability.Langlands
open _root_.Matrix ProbeData
open scoped ComplexConjugate RealInnerProductSpace

variable {α : Type}

def dyad (u : α → ℂ) : Herm α :=
  .mk (vecMulVec u (star u)) (by simp [IsHermitian])

lemma dyad_val (u : α → ℂ) : (dyad u).val = vecMulVec u (star u) := rfl

lemma dyad_zero : dyad (0 : α → ℂ) = 0 := Herm.ext (by simp [dyad_val])

variable [Fintype α]

def polar (u : Bool → α → ℂ) := dyad (u true) - dyad (u false)

lemma inner_dyad (u v : α → ℂ) :
    ⟪dyad u, dyad v⟫ = squared u v := by
  rw [Herm.inner_eq_trace, dyad_val, dyad_val, vecMulVec_mul_vecMulVec,
    trace_vecMulVec, dotProduct_smul, smul_eq_mul, squared]
  rw [show u ⬝ᵥ star v = conj (star u ⬝ᵥ v) by simp [dotProduct], Complex.mul_conj,
    Complex.ofReal_re]

lemma inner_polar (u v : Bool → α → ℂ) :
    ⟪polar u, polar v⟫ = signed u v := by
  rw [polar, polar, inner_sub_left, inner_sub_right, inner_sub_right]
  simp only [signed, inner_dyad]


lemma norm_polar {u : Bool → α → ℂ}
    (hu : ∀ p q, star (u p) ⬝ᵥ u q = if p = q then 1 else 0) :
    ‖polar u‖ = Real.sqrt 2 := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, inner_polar]
  norm_num [signed, squared, hu]

variable {G : Type} [Group G] [TopologicalSpace G]

lemma tuned_inner_dyad {u : G → α → ℂ} (hu : ∀ i, Age.Tuned (fun x => u x i)) (v : Herm α) :
    Age.Tuned (fun x => ⟪v, dyad (u x)⟫) := by
  simp only [Herm.inner_eq_trace, dyad_val, trace, diag_apply, mul_apply,
    vecMulVec_apply, Pi.star_apply]
  exact (Age.Tuned.sum (fun i _ => Age.Tuned.sum (fun j _ =>
    (Age.Tuned.const (v.val i j)).mul ((hu j).mul (hu i).conj)))).re

lemma tuned_inner_polar {u : G → Bool → α → ℂ} (hu : ∀ p i, Age.Tuned (fun x => u x p i))
    (v : Herm α) :
    Age.Tuned (fun x => ⟪v, polar (u x)⟫) := by
  simp only [polar, inner_sub_right]
  exact (tuned_inner_dyad (u := fun x => u x true) (hu _) v).sub
    (tuned_inner_dyad (u := fun x => u x false) (hu _) v)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
