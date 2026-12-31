module

public import OAI.NumberTheory.Langlands.AddCharacter.Whittaker

/-!
# Scaling the Whittaker character

Conjugation by a diagonal yields a change of additive character.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {n : ℕ} {R : Type} [CommRing R]

namespace MGL

/-- Diagonal element with all simple ratios equal to `x`, last entry one. -/
def scaleDiag (n : ℕ) : Rˣ →* MGL n R where
  toFun x := diag fun i => x ^ i.rev.val
  map_one' := by simp [← Pi.one_def]
  map_mul' _ _ := by simp only [mul_pow, ← map_mul]; rfl

lemma diag_conj_entry (a : Fin n → Rˣ) (g : MGL n R) (i j : Fin n) :
    (diag a * g * (diag a)⁻¹).val i j = (a i / a j).val * g.val i j := by
  rw [← map_inv, Units.val_mul, Units.val_mul, val_diag, val_diag,
    Matrix.mul_diagonal, Matrix.diagonal_mul, div_eq_mul_inv, Units.val_mul, Pi.inv_apply]
  ring

lemma diag_conj_unip (a : Fin n → Rˣ) {u : MGL n R} (hu : u ∈ unip n R) :
    diag a * u * (diag a)⁻¹ ∈ unip n R := by
  refine mem_unip_iff.mpr ⟨mem_borel.mpr fun i j hij => ?_, fun i => ?_⟩
  · rw [diag_conj_entry, mem_borel.mp (unip_le_borel hu) hij, mul_zero]
  · rw [diag_conj_entry, div_self', Units.val_one, one_mul, diag_of_mem_unip hu]

lemma scaleDiag_apply (n : ℕ) (x : Rˣ) :
    scaleDiag n x = diag fun i => x ^ i.rev.val := rfl

lemma simpleSum_scaleDiag (x : Rˣ) (g : MGL n R) :
    simpleSum (scaleDiag n x * g * (scaleDiag n x)⁻¹) = x * simpleSum g := by
  unfold simpleSum
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split
  · rw [scaleDiag_apply, diag_conj_entry,
      show i.rev.val = j.rev.val + 1 by simp [Fin.rev]; omega, pow_succ', mul_div_cancel_right]
  · rw [mul_zero]

/-- Conjugation on unipotent group by `scaleDiag`. -/
def scaleUnip (x : Rˣ) (u : unip n R) : unip n R :=
  ⟨scaleDiag n x * u.1 * (scaleDiag n x)⁻¹, diag_conj_unip _ u.2⟩

lemma scaleDiag_mul (x : Rˣ) (u : unip n R) :
    scaleDiag n x * u.1 = (scaleUnip x u).1 * scaleDiag n x :=
  (inv_mul_cancel_right _ _).symm

end MGL

namespace AddCharacter

open MGL

variable [TopologicalSpace R] [IsTopologicalRing R]

lemma whit_scaleUnip (ψ : AddCharacter R) (x : Rˣ) (u : unip n R) :
    ψ.whit (scaleUnip x u) = (ψ.scale x).whit u := by
  simp only [whit_apply, scaleUnip, simpleSum_scaleDiag, scale_apply]

lemma IsWhittaker.scale {ψ : AddCharacter R} {W : MGL n R → ℂ}
    (h : ψ.IsWhittaker W) (x : Rˣ) :
    (ψ.scale x).IsWhittaker (fun g => W (scaleDiag n x * g)) := by
  intro u g
  dsimp only
  rw [← mul_assoc, scaleDiag_mul, mul_assoc, h, whit_scaleUnip]

end AddCharacter
end OAI.NumberTheory.Langlands
