module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Episode
public import OAI.NumberTheory.Langlands.LatticeModifications.Kiosk
public import OAI.NumberTheory.Langlands.LatticeModifications.Keel.Interlock
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Halo

/-!
# Actual kiosk: wide lamp comparison

In a booked shooting at W ≥ 1. Use

* horizontal torches paid at W, widened along a shade;
* vertical fee shaft for a legend (ribbon vested at an ordinary unary site
  there), from period on that deck. VP plates on the paid lamps.
* stagger size ε affording a fee ceiling increase of at least W (`W ≤ ε*D`).

Obtain interlock, and agreement of low plates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KH

open Supply PIT _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place Filter

section

variable {I : Type} {M : Machine I} {p : Lamps M}

/-- Interlocking wedges; agreement at the floor. -/
structure Lock (s : PIT.Station I) (v k : ℚ → Bool → Plate p) (a ε : ℚ) : Prop where
  interlock x : Keel.Interlock s v k x (XP.Live s.F a x) ε
  low {x y} : XP.Live s.F a x y →
    OrdLE s x (k y true) (v 0 true) ∧ OrdLE s x (v 0 true) (k y true)

/-- Vertical plates of a period along the given ray. -/
def Sails {s : PIT.Station I} {h : Holders p} {σ : Type} {O : Pillar.Orchard σ}
    (q : Custodian.Period s h O) (e : O.Fee) (v : ℚ → Bool → Plate p) : Prop :=
  ∀ y, v y false = q.annual.plate 0 ((y : ℝ) • e) ∧ v y true = q.annual.lo 0 ((y : ℝ) • e)

end

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}

variable [Serre.Available.{0}]

/-- Wide-lamp activation in addition to the narrow kiosk. Every stagger
affording one locker displacement. -/
structure KioskPlus (D : Daylight S) (H' : Legend.Patch l)
    (h : m.Warranty s l H) : Prop extends Kiosk D H' h where
  lock {I : Type} {U : UFrame I} {y} {q : Lander.Shooting h.tape U y}
      {f g : Face} {t : Terrain l y} {j a R} {S₀ : Site R} {r} {ε : ℚ}
      {u : ∀ i, (q.lamps i).Shade ((q.run.years i).lamp)} {lit v} :
    q.Booked f → Held (o := m.outpost) h.plate q.d q.T t f g q.m (fun _ => q.W) →
    g.slots = {j} →
    Vested (o := m.outpost) D H' q.d q.T f g a S₀ r →
    (∀ᶠ i in U.f, (u i).Sound) →
    Sails (q.period H g (R.legend y j) t lit) S₀.e v →
    q.W ≤ (ε : ℝ) * S₀.D →
    Lock (q.station g) v
      (((h.narrow (fun _ => q.W) r).wide u).duo g a q.m).cut a ε

end OAI.NumberTheory.Langlands.LatticeModifications.KH
