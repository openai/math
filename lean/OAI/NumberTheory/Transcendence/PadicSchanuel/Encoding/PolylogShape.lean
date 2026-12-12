module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.TorusCoordinates
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.PolynomialFlags

/-!
# Shape of the polylogarithm encoding

Specialize the polylogarithm coordinate shape to a selected set of variables.
The encoding can reserve some scalar coordinates for its second stage.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel

structure PolylogEncodingShape {n : ℕ} (h : ℕ) (sel : Fin h → Fin n) where
  S : Type
  O : Type
  [finS : Fintype S]
  [decS : DecidableEq S]
  [finO : Fintype O]
  [decO : DecidableEq O]
  R : ℕ
  d : ℕ
  D : ℕ
  D_pos : 0 < D
  poly_le : D + d ≤ R
  index : S → ℕ
  index_pos : ∀ i, 0 < index i
  index_le : ∀ i, index i ≤ R
  extraS : S → Bool

namespace PolylogEncodingShape

attribute [instance] finS decS finO decO

variable {n h : ℕ} {sel : Fin h → Fin n} (d : PolylogEncodingShape h sel)

abbrev shape : Polylogarithm.Shape :=
  { d with Q := ThetaLimit n, Y := Fin h, sel := fun j => ThetaLimit.x (.inl (sel j)) }

def extra : d.shape.In → Bool := Sum.elim d.extraS (fun _ => false)

@[simp] lemma extra_inl (s) : d.extra (.inl s) = d.extraS s := rfl

@[simp] lemma extra_inr (j) : d.extra (.inr j) = false := rfl

end PolylogEncodingShape

end OAI.NumberTheory.Transcendence.PadicSchanuel
