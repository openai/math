module

public import OAI.NumberTheory.Langlands.Peg
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The two kinds of characters appearing in the answer

A panel character and the determinants of the separate wires, all
read off at the source of a residual edge.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Windlass

open Step Step.Edge Gauge _root_.Matrix

section

variable {G R I : Type} [Group G] [CommRing R] [Fintype I] [DecidableEq I]
  (g : G →* Matrix I I R) (P : I → Prop) [DecidablePred P]
  (h : ∀ x i j, P i → ¬ P j → g x i j = 0)

/-- Matrix action on a block quotient. -/
def block (w : ∀ x i j, P i → ¬ P j → g x i j = 0) :
    G →* Matrix (Subtype P) (Subtype P) R where
  toFun x := (g x).submatrix Subtype.val Subtype.val
  map_one' := by rw [map_one, submatrix_one _ Subtype.val_injective]
  map_mul' x y := by
    ext i j
    rw [map_mul, submatrix_apply, mul_apply, mul_apply,
      ← Fintype.sum_subtype_add_sum_subtype P]
    have hzero : ∑ k : {k // ¬ P k}, g x i k * g y k j = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [w _ _ _ i.property k.property, zero_mul]
    rw [hzero, add_zero]
    rfl

def letter (w : ∀ x i j, P i → ¬ P j → g x i j = 0) : G →* Rˣ :=
  (detMonoidHom.comp (block g P w)).toHomUnits

lemma letter_val (x : G) :
    (letter g P h x).val =
      ((g x).submatrix (Subtype.val (p := P)) Subtype.val).det := rfl

lemma letter_diagonal (x : G) (d : I → R)
    (hx : g x = diagonal d) :
    (letter g P h x).val = ∏ i, if P i then d i else 1 := by
  rw [letter_val, hx, submatrix_diagonal _ _ Subtype.val_injective,
    det_diagonal, ← Finset.prod_filter, Finset.prod_subtype
      _ (p := P) (by simp) d]
  rfl

end

variable {n : ℕ} {E R : Type} [CommRing R] (s : Step n E)

def window (e : E) : s.Edge (0 : R) →* Matrix (Fin n) (Fin n) R :=
  (Pi.evalMonoidHom _ e).comp (matrix.comp src)

/-- Determinant of the panel quotient (High block), in source gauge. -/
def panel : s.Edge (0 : R) →* Rˣ :=
  letter (window s s.factor) (s.High s.factor) <| by
    intro x i j hi hj
    change matrix (src x) _ _ _ = _
    have h := (s.across_iff_entries.mp x.across s.factor i j).1
    simpa [hi, hj] using h.symm

lemma panel_val (x : s.Edge (0 : R)) :
    (panel s x).val =
      ((matrix (src x) s.factor).submatrix
        (Subtype.val (p := s.High s.factor)) Subtype.val).det := rfl

/-- Wire determinant in source gauge. -/
def hub (e : E) : s.Edge (0 : R) →* Rˣ :=
  (detMonoidHom.comp (window s e)).toHomUnits

lemma hub_val (e : E) (x : s.Edge (0 : R)) :
    (hub s e x).val = (matrix (src x) e).det := rfl

variable [DecidableEq E]

lemma panel_screw (e : E) (i : Fin n) (u : Rˣ) :
    panel s (screw s 0 e i u) =
      if s.factor = e ∧ s.High e i then u else 1 := by
  apply Units.ext
  rw [panel, letter_diagonal _ _ _ _ _ (matrix_peg e i u s.factor),
    Finset.prod_eq_single i]
  · by_cases he : s.factor = e
    · subst e
      by_cases h : s.High s.factor i <;> simp [h]
    · simp [he]
  · intro j _ hj; simp [hj]
  · simp

lemma hub_screw (f e : E) (i : Fin n) (u : Rˣ) :
    hub s f (screw s 0 e i u) = if f = e then u else 1 := by
  apply Units.ext
  rw [hub_val, src_screw, matrix_peg, det_diagonal, Finset.prod_eq_single i]
  · by_cases he : f = e <;> simp [he]
  · intro j _ hj; simp [hj]
  · simp

lemma screw_map {A : Type} [CommRing A] {t : A} {t' : R}
    (f : A →+* R) (h : f t = t') (e : E) (i : Fin n) (u : Aˣ) :
    Edge.map f h (screw s t e i u) =
      screw s t' e i (Units.map f.toMonoidHom u) :=
  Edge.ext (map_peg e i u f) (map_peg e i u f)

section
variable [Fintype E]

/-- The exponents specifying a bill for an expansion. `rate` measures
charge in units of the *negative* panel character. -/
structure Bill (E : Type) where
  rate : ℤ
  axle : E → ℤ

omit [DecidableEq E] in
def Bill.voice (b : Bill E) : s.Edge (0 : R) →* Rˣ :=
  panel s ^ (-b.rate) * ∏ e, hub s e ^ b.axle e

omit [DecidableEq E] in
lemma voice_apply (b : Bill E) (x : s.Edge (0 : R)) :
    b.voice s x = panel s x ^ (-b.rate) * ∏ e, hub s e x ^ b.axle e := by
  simp [Bill.voice]

lemma voice_screw (b : Bill E) (e : E) (i : Fin n) (u : Rˣ) :
    b.voice s (screw s 0 e i u) =
      u ^ (if s.factor = e ∧ s.High e i then b.axle e - b.rate else b.axle e) := by
  rw [voice_apply, panel_screw, Finset.prod_eq_single e]
  · rw [hub_screw, ite_eq_left rfl]
    split
    · rw [sub_eq_add_neg, zpow_add, mul_comm]
    · simp
  · intro f _ hf
    simp [hub_screw, hf]
  · simp

end

end OAI.NumberTheory.Langlands.LatticeModifications.Windlass
