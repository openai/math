module

public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Garnish
public import OAI.NumberTheory.Langlands.LatticeModifications.Moray.Clear

/-!
# Berth authorization for garnishing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Inspector

open Filter Supply KH Filigree
open scoped _root_.Topology Ac
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [Serre.Available.{0}] [VelocityKit.{0}] {B : Backdrop} {o : Outpost B}
  {l : S.Scope o.p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I} {g : Rise l Unit}

open Moray Wall

structure Frond (D : Daylight S) (r : Reservoir) (c : Census)
    (o : Outpost B) (l : S.Scope o.p) : Prop where
  fuel : Moray.Fuel D r c o l
  balm : Balm o l D
  gala {y : _} {g : Rise l Unit} {I : Type} {U : UFrame I} {d : Deck U}
    {a : District g} {t : Terrain l y} {F' f : Face} {j K} {op : Ribbon o S} :
    Campaign a D (c.emblem l) d (fun _ => t) F' f j K →
    a.Paid d (fun _ => t) f j K (fun _ => op) →
    Garnish d t f j a (a.rate K) op

lemma Frond.garnish {D : Daylight S} {r : Reservoir} {c : Census}
    (h : Frond D r c o l) {t : Terrain l y} {f F' : Face} {d : Deck U}
    (berth : Berth t f F' d)
    {P : Pantry g} {K j v} {op : Ribbon o S}
    (clear : P.Clear D r K t f j v op) :
    Garnish d t f j (P.district D v) (P.rate D K) op :=
  h.gala (clear.toGate.campaign h.fuel berth v) (clear.paid berth)

end OAI.NumberTheory.Langlands.LatticeModifications.Inspector
