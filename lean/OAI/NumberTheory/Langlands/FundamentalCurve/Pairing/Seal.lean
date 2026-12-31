module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Folio

/-! # Tropical value of a pair -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open CategoryTheory Sites Forms HeckeLFunctions Lift

variable {k : Type} [Field k] [Points k]
variable {n : ℕ} {K : Kit k}
variable {D : Display k}
variable {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]
variable {U : Setup D P} {X : D.Test} {F : Panel K (K.ord n) X.base.unop}
variable {m : Metering K}


/-- Tropical symbol sheaf. -/
noncomputable abbrev dPaper (U : Setup D P) : VP D := decPull (Deco.dSheaf k) U.family

variable (U X F m)

/-- Tropical value of a pair globally, using a tally on the ordinary chart. -/
def Seal (t : K.T n) (p : P) (x : Γₘ (dPaper U)) : Prop :=
  Tallies U X F m t p (x.app X)

/-- Availability of a global tropical value. -/
def Sealed (t : K.T n) (p : P) : Prop :=
  ∃ x, Seal U X F m t p x

/-- Tropical value of a pair if available. -/
@[no_expose] noncomputable def stamp (t : K.T n) (p : P) : Γₘ (dPaper U) :=
  Classical.epsilon (Seal U X F m t p)

variable {U X F m} {t t' : K.T n} {p p' : P}

variable {x y : Γₘ (dPaper U)}

theorem Page.seal_unique (g : Page U X F m)
    (hx : Seal U X F m t p x) (hy : Seal U X F m t p y) : x = y :=
  Γₘ.chart_injective g.reaches (g.rated.well.unique hx hy)

theorem Sealed.stamped (h : Sealed U X F m t p) :
    Seal U X F m t p (stamp U X F m t p) :=
  Classical.epsilon_spec h

theorem Seal.eq (hx : Seal U X F m t p x) (g : Page U X F m) :
    stamp U X F m t p = x :=
  g.seal_unique (Sealed.stamped ⟨x,hx⟩) hx

namespace Page

variable (g : Page U X F m)
include g

theorem seal_zero : Seal U X F m 0 0 0 :=
  letI := g.good
  Tallies.zero U X F m

theorem stamp_zero : stamp U X F m 0 0 = 0 := g.seal_zero.eq g

variable [IsOrderedAddMonoid P] [IsOrderedModule ℝ P]

theorem seal_smul (hx : Seal U X F m t p x) (a : ℝ) :
    Seal U X F m (a • t) (a • p) (a • x) :=
  letI := g.good
  Tallies.smul hx a

theorem stamp_smul (h : Sealed U X F m t p) (a : ℝ) :
    stamp U X F m (a • t) (a • p) = a • stamp U X F m t p :=
  (g.seal_smul h.stamped a).eq g

variable [NeZero n]

theorem seal_add (hx : Seal U X F m t p x) (hy : Seal U X F m t' p' y) :
    Seal U X F m (t+t') (p+p') (x+y) :=
  letI := g.good
  Tallies.add hx hy g.valid

theorem stamp_add (h : Sealed U X F m t p) (h' : Sealed U X F m t' p') :
    stamp U X F m (t+t') (p+p') = stamp U X F m t p + stamp U X F m t' p' :=
  (g.seal_add h.stamped h'.stamped).eq g

end Page

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
