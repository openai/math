module

public import OAI.NumberTheory.Langlands.LatticeModifications.Windlass.Beam.Lift

/-!
# The local determinant formula

Adjacent stable stages, the gauge of their quotient, and the character
charged for this expansion.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Windlass

open Step _root_.Matrix

lemma pow_zsum {G J : Type} [CommGroup G] (x : G) (s : Finset J) (w : J → ℤ) :
    x ^ (∑ i ∈ s, w i) = ∏ i ∈ s, x ^ w i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ h ih => simp [h, zpow_add, ih]

/-- A pair of adjacent stages. -/
structure Expansion (I : Type) where
  early : I → ℤ
  late : I → ℤ
  length i : early i ≤ late i ∧ late i ≤ early i + 1

namespace Expansion

variable {I : Type} (f : Expansion I)

/-- Coordinate axes of the expansion quotient. -/
def Moves (i : I) : Prop := f.early i < f.late i

instance (i : I) : Decidable (f.Moves i) :=
  inferInstanceAs (Decidable (_ < _))

set_option backward.isDefEq.respectTransparency.types false in
lemma step (i : I) :
    f.late i = f.early i + if f.Moves i then 1 else 0 := by
  have := f.length i
  simp only [Moves]
  split <;> omega

variable {n : ℕ} {E : Type} [DecidableEq E] [Fintype I] [DecidableEq I]
  {w : Weights n E I} {C : Cell}

abbrev bill (s : Stroke n E) (w : Weights n E I) (f : Expansion I) : Bill E :=
  s.bill w f.Moves

structure Stable (B : Beam w C) (s : Stroke n E) (f : Expansion I) : Prop where
  early : B.Stable s f.early
  late : B.Stable s f.late

namespace Stable

variable {s : Stroke n E} {B : Beam w C} {f} (h : f.Stable B s)

/-- Gauge of the late stage, reduced. -/
def action (h : f.Stable B s) : s.step.Edge C.t →* Matrix I I C.R :=
  C.ρ.mapMatrix.toMonoidHom.comp h.late.gauge

lemma quotient_zero (x : s.step.Edge C.t) (i j : I)
    (hi : f.Moves i) (hj : ¬ f.Moves j) :
    h.action x i j = 0 := by
  have he : f.late i - f.late j = 1 + (f.early i - f.early j) := by
    rw [f.step i, f.step j, ite_eq_left hi, ite_eq_right hj]; omega
  have e : h.late.gauge x i j = C.t * h.early.gauge x i j := by
    apply C.inj
    rw [h.late.gauge_eq, map_mul, h.early.gauge_eq, he,
      C.pow_add, C.pow_one, mul_assoc]
  change C.ρ (h.late.gauge x i j) = 0
  rw [e, map_mul, C.red, zero_mul]

/-- The determinant on the expansion quotient. -/
def fee (h : f.Stable B s) : s.step.Edge C.t →* C.Rˣ :=
  letter h.action f.Moves h.quotient_zero

lemma fee_val (x : s.step.Edge C.t) :
    (h.fee x).val =
      ((h.action x).submatrix (Subtype.val (p := f.Moves)) Subtype.val).det := rfl

lemma fee_peg (e : E) (k : Fin n) (u : C.Aˣ) :
    h.fee (screw s.step C.t e k u) =
      Units.map C.ρ.toMonoidHom u ^ (∑ i, if f.Moves i then w i e k else 0) := by
  let v := Units.map C.ρ.toMonoidHom u
  have a : h.action (screw s.step C.t e k u) =
      diagonal (fun i => (v ^ w i e k).val) := by
    change C.ρ.mapMatrix (h.late.gauge _) = _
    rw [h.late.gauge_peg, RingHom.mapMatrix_apply, diagonal_map (map_zero _)]
    simp only [v, ← map_zpow]
    rfl
  apply Units.ext
  rw [fee, letter_diagonal _ _ _ _ _ a, pow_zsum, Units.coe_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  split
  · rfl
  · simp

/-- Local billing theorem. The expansion determinant agrees exactly
with the bill (panel and central characters) read on reduction. -/
theorem local_fee [Fintype E] [IsLocalRing C.A] (splitOne : SplitsOne C.A) :
    h.fee = ((f.bill s w).voice s.step).comp (Edge.map C.ρ C.red) :=
  s.fingerprint w _ splitOne C.ρ C.red h.fee h.fee_peg

end Stable
end Expansion

end OAI.NumberTheory.Langlands.LatticeModifications.Windlass
