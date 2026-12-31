module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Scene

/-! The static part of an arena and a duo (before setting up the turret). -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open Peak PIT Supply Lab Wall

variable {r : Roster} {I : Type}

/-- Arena data before choosing a turret. -/
structure Council (S : Shape r) (B : Machine I) where
  wharf : Wharf B
  mask : ∀ i, B.Mask i
  m : Mount S wharf.st.F

namespace Council

variable {S : Shape r} {B : Machine I}

/-- Set up the arena at a turret. -/
abbrev arena (c : Council S B) (R : Turret) : Arena S B :=
  ⟨c.wharf, R, c.mask, c.m⟩

/-- Duo data before choosing a turret. -/
structure Cart (c : Council S B) (x y : Pod S B) where
  saddle : Saddle c.m x.P y.P
  C : ℚ

variable {c : Council S B} {x y : Pod S B}

/-- Set up the duo at a turret. -/
abbrev Cart.duo (p : Cart c x y) (R : Turret) : Duo x y (c.arena R) :=
  ⟨p.saddle, p.C⟩

end Council

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
