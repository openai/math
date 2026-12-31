module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Folio
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Descent

/-! # Reductibility of lifts -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
open CategoryTheory Sites Forms HeckeLFunctions Lift

variable {k : Type} [Field k] [Points k]
variable {n : ℕ} {K : Kit k} {b : Bunch K.G.Z n}
variable {D : Display k} {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]
variable {U : Setup D P} {X : D.Test}

variable {F : Panel K (K.ord n) X.base.unop} {m : Metering K}

theorem Rated.pb_top {F : Panel K b X.base.unop} (h : Rated U X F m) :
    (U.dec X).pb = ⊤ :=
  top_unique fun x _ => h.pb x

theorem Page.abundant [U.Good] (g : Page U X F m) (hb : U.ord.Brackets) :
    U.Abundant X :=
  Setup.abundant hb g.rated.pays

variable {D' : Display k} {V : Setup D' P} {A : DisplayMap D D'}
variable (f : Folio V U A X F m)
include f

theorem Folio.policy : Policy V.family A X where
  pb := f.large.rated.pb_top
  reaches := f.small.reaches
  descends Q hempty x hx := f.descends Q hempty x fun _ Y _ h f g _ _ => hx Y h.pb_top f g

theorem Folio.redChart [IsOrderedAddMonoid P] [IsOrderedModule ℝ P]
    [IsSite D] [IsSite D'] [HaveOmega k] (hb : V.ord.Brackets) :
    U.RedChart X := by
  have := f.large.good
  have := f.small.good
  exact f.cmp.redChart Function.surjective_id f.policy (f.large.abundant hb)

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
