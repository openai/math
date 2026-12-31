module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Shore
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.RenewalWage

/-!
# The fusion entry captures the salary cut
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}


set_option autoImplicit false

open Tide Stereo
variable [Serre.Available.{0}] [Db.Law] {t : Twin}
  {O : Objective (f.years I) U t.fx m} {P : Objective (f.years I) U t.fy m}
  {g : Focus O} {h : Focus P} {Z : Type}

abbrev Objective.Prints {F : Face} (O : Objective (f.years I) U F m) (p : O.Token) :=
  O.head.live (O.w p) (O.fee p)

abbrev Lens.snap {F : Face} {O : Objective (f.years I) U F m} {g : Focus O}
    (x : Lens g) {p : O.Token} (hp : O.Prints p) :=
  x.photo p (O.root_live hp)

/-- Every live pair of photographs exactly captures the wage ingress. -/
def Captures (t : Twin)
    {O : Objective (f.years I) U t.fx m} {P : Objective (f.years I) U t.fy m}
    {g : Focus O} {h : Focus P} (x : Lens g) (y : Lens h)
    (w : Wage U (f.lamp m) Z) (cost : O.D → P.D → ℚ) :=
  ∀ {p q} (hp : O.Prints p) (hq : P.Prints q),
    ((x.snap hp).twice (y.snap hq)).range =
      w.cut (O.w p + P.w q) (cost (O.fee p) (P.fee q)) _

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
