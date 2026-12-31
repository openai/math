module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Dress.Train

/-!
# Detector dress motivation: tailoring at preferred widths
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point


namespace Dress

open _root_.Filter Supply Terrain

variable {I : Type}

/-- An enlargement valid with no zoom assumptions off the hull.
All slots retained when the tailor works in a palette with the original slots. -/
structure Woven (D : Dress) (U : UFrame I) (z : I → Badge → ℕ) (A : Badges) : Prop where
  sub : A ⊆ D.keep
  anchor : D.a ∈ A
  fast : Terrain.Fastest U z D.hull D.a
  flight : Flight U D.hull Badge.chip (fun i => (lens (z i)).micro)
  wide (i) : z i D.wide = z i D.a
  workers (i b) : b ∈ D.price → z i b = z i D.a

/-- Can tailor the given packet class for co-large widths.
`p` records arbitrary metadata; the planner preserves this marking when
selecting the worker galleries to send for approval. -/
def Tailor (U : UFrame I) (z : I → Badge → ℕ) (A : Badges) (f : Face)
    (p : Dress → Prop) :=
  ∀ᶠ W : ℚ in atTop, ∀ n, 2 ≤ n → ∃ D : Dress,
    D.Woven U z A ∧ D.f = f ∧ D.W = W ∧ D.n = n ∧ p D

end Dress

end OAI.NumberTheory.Langlands.LatticeModifications.Point
