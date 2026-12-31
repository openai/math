module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Orchestra.Motor
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Orchestra.Harmony

/-!
Masked conjugation.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.LinearAlgebra.Langlands OAI.NumberTheory.Langlands OAI.ArithmeticGeometry.Langlands.FF Filter Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Orchestra

open scoped TensorProduct Matrix.Norms.Elementwise
open Paint Reflect Costume Pricing Disc ArithmeticGeometry.Langlands.PlusSt ArithmeticGeometry.Langlands.PlusSt Tube Index Axle Matrix MatrixTape MatrixTape

variable {p : ℕ}[Fact p.Prime]
variable {L : Type}[NontriviallyNormedField L]
variable {ι : Type}[Fintype ι][DecidableEq ι]{d : ι → ℕ}

def twisted (f : Frame p d L) (z : Gp p → L) (g : Gp p) : Blocks d L :=
  fun i => z g • f.rho g i

private lemma hand_cont (A : Gp p → Blocks d L)
    (c : ∀ i j k, Continuous fun g => A g i j k) :
    Continuous (fun g => hand (A g)) := by
  apply continuous_matrix
  rintro ⟨i, k, l⟩ ⟨j, m, n⟩
  by_cases h : i = j
  · subst j
    simp_rw [hand_here]
    split <;> [exact c ..; exact continuous_const]
  · simp_rw [hand_far _ h]
    exact continuous_const

private lemma hand_safe (A : Blocks d L) (h : ∀ i j k, ‖A i j k‖ ≤ 1) :
    ‖hand A‖ ≤ 1 := by
  apply (Matrix.norm_le_iff zero_le_one).mpr
  rintro ⟨i, k, l⟩ ⟨j, m, n⟩
  by_cases e : i = j
  · subst j
    rw [hand_here]
    split <;> [exact h ..; simp]
  · rw [hand_far _ e]; simp

variable {f : Frame p d L} {z : Gp p → L}

private lemma bound (hf : f.Basic) (b : L) (hb : ‖b‖ = 1) (g) :
    ‖hand (fun i => b • f.rho g i)‖ ≤ 1 := by
  apply hand_safe
  intro i j k
  rw [Matrix.smul_apply, norm_smul, hb, one_mul]
  exact (norm_le_pi_norm (flat (f.rho g)) ⟨i, j, k⟩).trans (hf.integral g)

private lemma cancel (f : Frame p d L) (b c : L) (g h : Gp p) (n : b * c = 1) (e : g * h = 1) :
    hand (fun i => b • f.rho g i) * hand (fun i => c • f.rho h i) = 1 := by
  rw [hand_mul _ _ 1, hand_one]
  intro i
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, n, one_smul]
  exact congrFun (show f.rho g * f.rho h = 1 by rw [← map_mul, e, map_one]) i

variable [IsUltrametricDist L]

def conj (f : Frame p d L) (z : Gp p → L) (t : Mask (Shape d) L) (g) :=
  t.full⁻¹.val * hand (twisted f z g) * t.full.val

private lemma magnetic (hf : f.Basic) (n : ∀ g, ‖z g‖ = 1) (t : Mask (Shape d) L) (s : Safe t.full)
    (g) : ∃ U : Change (Shape d) L, Safe U ∧ U.val = conj f z t g := by
  have ne : z g ≠ 0 := norm_ne_zero_iff.mp ((n _).symm ▸ one_ne_zero)
  let B : Change (Shape d) L :=
    ⟨hand (twisted f z g), hand (fun i => (z g)⁻¹ • f.rho g⁻¹ i),
      cancel f _ _ _ _ (mul_inv_cancel₀ ne) (mul_inv_cancel g),
      cancel f _ _ _ _ (inv_mul_cancel₀ ne) (inv_mul_cancel g)⟩
  have c : Safe B := ⟨bound hf _ (n _) _, bound hf _ (by rw [norm_inv, n, inv_one]) _⟩
  exact ⟨_, (s.inv.mul c).mul s, rfl⟩

theorem field_tape (hf : f.Basic) (rc : ∀ i j k, Continuous (fun g => f.rho g i j k))
    (cz : Continuous z) (n : ∀ g, ‖z g‖ = 1)
    (t : Mask (Shape d) L) (s : Safe t.full) :
    ∃ v : Gp p → Tape (Shape d) L,
      (∀ g, ‖conj f z t g‖ ≤ 1) ∧ (∀ g x, v g x = conj f z t g *ᵥ x) ∧
      (∀ x, Continuous fun g => v g x) ∧
      (∀ g x, t.full.val *ᵥ v g x = z g • MatrixTape.left (f.rho g) (t.full.val *ᵥ x)) := by
  choose U a b using magnetic hf n t s
  let v := fun g => axis (a g)
  have w (g x) : v g x = conj f z t g *ᵥ x := by rw [← b]; rfl
  refine ⟨v, fun g => b g ▸ (a g).front, w, fun x => ?_, fun g x => ?_⟩
  · simp_rw [w]
    have hc : Continuous fun g => hand (twisted f z g) :=
      hand_cont _ fun i j k => cz.smul (rc i j k)
    exact ((continuous_const.mul hc).mul continuous_const).matrix_mulVec continuous_const
  · rw [w, conj, mulVec_mulVec, ← mul_assoc, ← mul_assoc, t.full.mul_inv, one_mul,
      ← mulVec_mulVec]
    unfold twisted
    rw [← hand_smul, smul_mulVec, hand_vec]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Orchestra
