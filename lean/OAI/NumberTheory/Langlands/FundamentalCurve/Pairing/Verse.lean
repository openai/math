module
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Aligns
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel.Engraves

/-! # Linking leaf to harmonic chart and alignment -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
open CategoryTheory Sites Forms HeckeLFunctions Lift

variable {k : Type} [Field k] [Points k]
variable {n : ℕ} {K : Kit k}
variable {D : Display k} {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]
variable {U : Setup D P} {X : D.Test}

variable {E : Display k}

/-- Form entry inscribed on chart; alignment (referring to the enlarged
site) suffices for membership in the leaf's domain. -/
structure Verse (m : Metering K) (X : D.Test) (F : Panel K (K.ord n) X.base.unop)
    (L : Orders E P) (Y : E.Test) (G : Panel K (K.ord n) Y.base.unop)
    (l : U.Leaf (K.V n)) : Prop where
  engraves (v) : F.Engraves m v (l.formsAt X v)
  mem {t p} : Aligned L Y G m t p → (t,p) ∈ l.domain

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
