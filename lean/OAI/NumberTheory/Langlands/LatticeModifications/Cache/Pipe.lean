module

public import OAI.NumberTheory.Langlands.Price.Scripts

/-! # Bounded extension test -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache

open CategoryTheory DG

variable {R X Y : DGCat.{0}} [Stable X] [Stable Y]
variable (P : Price X.triCat) (j : Enh R X) (Q : Price Y.triCat)

/-- Bounded after extension. -/
def Pipe (F : Enh R Y) : Prop :=
  ∃ G : Enh X Y, P.MapBounded Q G.h ∧ Nonempty (G.comp j ≅ F)

structure Tip (d k : ℝ) (x : X.Obj) (y : Y.Obj) : Prop where
  ge {p} : P.Ge p x → Q.Ge (p - d) y
  low {p} : P.Low p x → Q.Low (p + d) y
  mass : Q.mass y ≤ k * P.mass x

/-- Test on SRC apices. -/
def Flue (F : Enh R Y) : Prop :=
  ∃ d k : ℝ, ∀ (Z : Diag seq R) x (u : j.comp Z ⟶ x), P.SRC u →
    ∃ y, ∃ v : F.comp Z ⟶ y, Q.SRC v ∧ Tip P Q d k (x.ob 0) (y.ob 0)

/-- Generation license at the indicated price. -/
structure Hearth [Stable R] : Prop where
  dc : P.DirectComplete
  pres : seq.Presents (P.Pres j) j

end OAI.NumberTheory.Langlands.LatticeModifications.Cache
