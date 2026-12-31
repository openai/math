module
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Prelude
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Kiosk.Circus
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar.Stock
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar.Clasp
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar.Collateral
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Scroll
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Reaches.Reach

/-! # Annual coupon taker

Authority requested: aperture-independent CanFile for any equipped
collar; for collar in any actual layout with those unary credentials,
when we enroll the aperture with the designated jobs, have wages
and approval, quest, reach and collateral, issue the agreed coupon at
any choice of gearwheels.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver

open PIT Supply Wall Cache Emission Peak Rees Teller Mandate

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
    {q : Nat.Primes} {l : S.Scope q} {y : ℕ → S.QuakeShape}
    {P : Site l y}
    {I : Type} {C : Ac.{0}} [Tensor C] {T : Theme I}
    {x : Years C T} {U : UFrame I} {m : T.Records} {p : x.Wide}

variable {v : Van U m (x.wide p m).lamp P}
variable {j : Jubilee P}
variable {h : Perch x U P.X P.Y m}

namespace Scroll
variable [Serre.Available.{0}]

variable (w : Scroll v j h)

structure Roll : Prop where
  wages : ∃ c, j.Wages v.cab c (roles h)
  pay : ∃ P R, (h.kiosk w.moon).Enrolled (duo v j h) P R (j.bourse v.cab (roles h))
  quest : Cuisine.Quest.Shines v.cab w.curtain w.aperture
  window : w.aperture ∈ Rees.Window w.shore
  reachesX : Reaches j.L.C w.aperture j.L.hx w.βx
  reachesY : Reaches j.L.C w.aperture j.L.hy w.βy
  layout : h.Valid U
  collateral : Collar.Collateral w.cart w.cart.hull

variable [DG.RoofLaw]

def Taker :=
  ∀ {b n} {e : (collar v j h).Receivers} {d : (collar v j h).Gears b n},
    (collar v j h).Equipped b n → e.OK → d.Ready →
    Nonempty (Collar.Clasp e d w.cart w.cart.hull (j.bourse v.cab (roles h)) w.margin w.aperture)

end Scroll
end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
open PIT Supply Wall Cache Emission Peak Rees Teller Mandate

class TakerLaw : Prop where
  file [Serre.Available.{0}] [DG.RoofLaw]
    {I : Type} {C : Ac.{0}} [Tensor C] {T : Theme I}
    {x : Years C T} {U : UFrame I} {m : T.Records} {p : x.Wide}
    {F G : Face} {r : Roster} {S : Wall.Shape r}
    {h : Perch x U F G m}
    {D : Collar h p S} {b : x.Buttons} {n : ℕ → ℕ} :
    D.Equipped b n → D.CanFile b n
  issue [Serre.Available.{0}] [DG.RoofLaw]
    {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
    {q : Nat.Primes} {l : S.Scope q} {y : ℕ → S.QuakeShape}
    {P : Site l y}
    {I : Type} {C : Ac.{0}} [Tensor C] {T : Theme I}
    {x : Years C T} {U : UFrame I} {m : T.Records} {p : x.Wide}
    {v : Van U m (x.wide p m).lamp P} {j : Jubilee P} {h : Perch x U P.X P.Y m}
    {w : Scroll v j h} : w.Roll → w.Taker

end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
