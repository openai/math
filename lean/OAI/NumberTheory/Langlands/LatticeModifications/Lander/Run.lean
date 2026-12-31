module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Locker
public import OAI.NumberTheory.Langlands.LatticeModifications.Year
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Sleeve
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.ShadeDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Sun

/-!
# Paid year windows
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Lander

open Supply Filter PIT Costume Emission
open scoped Ac

variable {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {T : Theme I}

/-- Years with two kinds of lamp: bare when steady and measured at view
`d`; paid when boosted with a fiscal lens at higher aperture `e`. -/
structure Run (E : Costumer K) (T : Theme I) where
  actor : Yearly E T
  win (i : I) : Window (actor i).a
  d : I → ℝ
  e : I → ℝ

namespace Run

variable (R : Run E T)

abbrev views : ∀ i, (R.actor i).View := fun i => (R.win i).view (R.d i)

abbrev years := R.actor.years R.views

abbrev buttons : R.years.Buttons := R.actor.buttons R.views

abbrev locker (i) := (R.win i).locker (R.e i)

abbrev pay (i) : (R.locker i).Pay := (R.win i).pay (R.d i) (R.e i)

abbrev paid (m : T.Records) : Viewer (R.years.machine m) where
  lamp i := (R.pay i).lamp
  mask _ := ()

abbrev holder (m : T.Records) : Holders (R.paid m).lamp :=
  fun i => (R.pay i).holder

/-- Generators of suns at each year. -/
abbrev Coin :=
  ∀ i, Mor (tUnit (R.actor i).B.N) (tUnit (R.actor i).B.N)

abbrev sun (m : T.Records) (x : R.Coin) : Sun (R.years.machine m) where
  act i _ := x i

structure Open : Prop where
  pos (i) : 0 < R.d i
  le (i) : R.d i ≤ R.e i

def Lit : Prop := ∀ i, (R.pay i).lamp.Lit

/-- Ground laws reusable across records. Any commitment in addition to
these (inner scalar interface, tier release, etc.) is negotiated separately. -/
structure Ground : Prop extends R.Open where
  lit : R.Lit
  full (i) : (R.pay i).lamp.Full
  sleeve (i) : Custodian.Sleeve (R.pay i).holder
  unit (i) : (R.pay i).lamp.unit = 1
  width (i) : (R.pay i).width = R.d i
  high (i) : (R.locker i).c.W = R.e i
  shade (i) : ∃ S : (R.pay i).lamp.Shade (R.years i).lamp, S.Sound
  acts (t : I → ℝ) :
    ∃ x : R.Coin, ∀ m i X, (R.sun m x).acts (R.paid m) i X =
      ((R.pay i).alpha (t i)).app _
  aboard {U : UFrame I} {p s d f m} :
    R.years.Age U p s d f m → Aboard (m.station U f) (R.paid m).lamp

lemma Ground.floor {R : Run E T} (h : R.Ground) (s : Station I) (m : T.Records) :
    unitFloor s (R.paid m).lamp :=
  ⟨1,one_pos,.of_forall fun i => (h.unit i).ge⟩

end Run
end Lander

end OAI.NumberTheory.Langlands.LatticeModifications
