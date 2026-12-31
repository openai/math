module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.FullTestSyntax
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Passage
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Amber

/-!
# Marker contexts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

open PIT Supply

variable {I : Type} {M : Machine I}

/-- Metered by marker: marked wide sheet with bounded normalized mass. -/
structure Meter (s : Station I) (m : I → Marker) (p : Sheet M.N Idle) : Prop
    extends Wide s p where
  regular : s.Open p.box.use
  badge : Badge s p.box m
  mass : ∃ c, ∀ᶠ i in s.U.f, weight M p.box i * s.unit m i ≤ c

structure Glint (s : Station I) (m : I → Marker) (p : Sheet M.N Idle) : Prop
    extends Meter s m p where
  white : s.F.White p.tag.width

namespace Stock
variable (S : Stock M)

structure Shown (x : Context M Idle) (p : Sheet M.N Idle) : Prop where
  use : x.Use S.s p.box.use
  white : S.F.White (x.sheet * p).tag.width

variable [Serre.Available.{0}]

abbrev reader : Reader M Idle := S.v.reader S.U

end Stock

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
