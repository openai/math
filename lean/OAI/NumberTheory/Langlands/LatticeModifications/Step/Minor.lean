module

public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Edge
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The low minor
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Step

variable {n : ℕ} {E : Type} (s : Step n E)
  {R : Type} [CommRing R]

/-- Low block determinant in the active factor. -/
def lowMinor (g : Gauge n E R) : R :=
  let I := {i // ¬ s.High s.factor i}
  ((Gauge.matrix g s.factor).submatrix (fun i : I => i.val) (fun i : I => i.val)).det

lemma map_lowMinor {S : Type} [CommRing S] (f : R →+* S) (g : Gauge n E R) :
    f (s.lowMinor g) = s.lowMinor (Gauge.map f g) :=
  f.map_det _

end OAI.NumberTheory.Langlands.LatticeModifications.Step
