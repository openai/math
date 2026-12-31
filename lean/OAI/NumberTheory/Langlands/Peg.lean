module

public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Edge
import Mathlib.LinearAlgebra.Matrix.Swap

/-!
# Pegs for edge-group characters

One-coordinate scalings. Their character values depend only on wire and block.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Windlass

open Step Step.Edge Gauge _root_.Matrix

variable {n : ℕ} {E A B I : Type} [CommRing A] [CommRing B]
  [Fintype I] [DecidableEq I]

def dial (d : I → Aˣ) : (Matrix I I A)ˣ where
  val := diagonal (fun i => (d i).val)
  inv := diagonal (fun i => ((d i)⁻¹).val)
  val_inv := by simp
  inv_val := by simp

variable [DecidableEq E] (s : Step n E) (t : A)

/-- Scale one coordinate. -/
def peg (e : E) (i : Fin n) (u : Aˣ) : Gauge n E A :=
  fun f => dial fun j => if f = e ∧ j = i then u else 1

lemma matrix_peg (e : E) (i : Fin n) (u : Aˣ) (f : E) :
    matrix (peg e i u) f =
      diagonal (fun j => if f = e ∧ j = i then u.val else 1) := by
  change diagonal _ = _
  congr 1
  funext j
  dsimp only
  split <;> rfl

lemma map_peg (e : E) (i : Fin n) (u : Aˣ) (φ : A →+* B) :
    Gauge.map φ (peg e i u) = peg e i (Units.map φ.toMonoidHom u) := by
  apply Gauge.matrix_injective
  funext f
  rw [Gauge.matrix_map, MatFamily.map_apply, matrix_peg, matrix_peg,
    RingHom.mapMatrix_apply, diagonal_map (map_zero φ)]
  congr 1
  funext j
  split
  · rfl
  · exact map_one φ

/-- The same peg, on both ends. -/
def screw (e : E) (i : Fin n) (u : Aˣ) : s.Edge t :=
  .mk (peg e i u) (peg e i u) <| by
    rw [across_iff_entries]
    intro f k l
    rw [matrix_peg, diagonal_apply]
    by_cases h : k = l
    · subst l; exact ⟨mul_comm _ _, mul_comm _ _⟩
    · simp [h]

@[simp] lemma src_screw (e : E) (i : Fin n) (u : Aˣ) :
    src (screw s t e i u) = peg e i u := rfl

@[simp] lemma dst_screw (e : E) (i : Fin n) (u : Aˣ) :
    dst (screw s t e i u) = peg e i u := rfl

variable {s t}

/-- Values need only be computed on one row per block. -/
lemma screw_same {H : Type} [CommGroup H] (χ : s.Edge t →* H)
    {e : E} {i j : Fin n} (h : s.High e i ↔ s.High e j) (u : Aˣ) :
    χ (screw s t e i u) = χ (screw s t e j u) := by
  let g : Gauge n E A := fun f =>
    if f = e then GeneralLinearGroup.swap A i j else 1
  have support (f : E) (k l) (hne : matrix g f k l ≠ 0) :
      (s.High f k ↔ s.High f l) ∧
      (f = e ∧ k = i ↔ f = e ∧ l = j) := by
    rw [matrix_apply] at hne
    by_cases hf : f = e
    · subst f
      have hl : l = Equiv.swap i j k := by
        contrapose! hne
        simp [g, swap, Ne.symm hne]
      rw [hl]
      constructor
      · by_cases hi : k = i
        · subst k; rwa [Equiv.swap_apply_left]
        by_cases hj : k = j
        · subst k; rw [Equiv.swap_apply_right]; exact h.symm
        rw [Equiv.swap_apply_of_ne_of_ne hi hj]
      · rw [← Equiv.eq_symm_apply]; simp
    · have : k = l := by
        contrapose! hne; simp [g, hf, one_apply, hne]
      simp [this, hf]
  let S : s.Edge t := .mk g g <| by
    rw [across_iff_entries]
    intro f k l
    by_cases h0 : matrix g f k l = 0
    · simp [h0]
    · simp [(support f k l h0).1, mul_comm]
  have hg : peg e i u * g = g * peg e j u := by
    apply matrix_injective
    ext f k l
    rw [map_mul, map_mul, Pi.mul_apply, Pi.mul_apply, matrix_peg, matrix_peg,
      diagonal_mul, mul_diagonal]
    by_cases h0 : matrix g f k l = 0
    · simp [h0]
    · simp [(support f k l h0).2, mul_comm]
  have hs : screw s t e i u * S = S * screw s t e j u :=
    Edge.ext hg hg
  apply mul_right_cancel (b := χ S)
  rw [← map_mul, hs, map_mul, mul_comm]

end OAI.NumberTheory.Langlands.LatticeModifications.Windlass
