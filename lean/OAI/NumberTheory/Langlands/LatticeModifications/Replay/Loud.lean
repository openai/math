module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Lyrics

/-! # Uniform seed bound for moving tests -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open scoped Ac

open _root_.CategoryTheory Recording

variable {R : Route} {h : Colors (R.X 0)} {P : Partner (R.X 0) R.f}
variable {E : R.LastEdge} {F : Film E P h}
variable {D : Ac.{0}} [Tensor D] [Abel D] [Measured D]


/-- Input for hearing tests. -/
structure Loud (F : Film E P h) (p : ℝ) : Prop where
  law : LensLaw R.G (R.X 1)
  natural : F.Local
  exact : TriCat.Exact E.L
  pos (A : Blend R) : band R (E.L.obj A.val)
  cost : 0 ≤ p
  bound (X) : (R.Q 0).mass (E.L.obj X) ≤ p * (R.X 1).Q.mass X
  rect : P.Rectangular

abbrev Note.retune {U V : (R.X 1).Act} (a : Note E U)
    (l : a.A.val ⟶ R.γ.obj V) : Note E V :=
  ⟨a.A,l,a.m⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Replay
