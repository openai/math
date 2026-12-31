module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.KioskPlus
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Canton
public import OAI.NumberTheory.Langlands.LatticeModifications.Paycheck

/-!
# Raw KH wages and campaign activation

Seam for ignition of XP appointments in a unary province:

* `Salary`: wages offered on a stationed campaign. At widths bounded
  below (any fixed narrow width included), year income on the KH
  wedge including mixed invoices for raw products. Incidence against
  all actual VP receipts, even though no interlocking assumed.
* `Post`: wages offered at every eligible campaign.
* `Runway`: ignition and compatibility, for campaigns with a
  little room to spare and a calibrated VP site.

Plan: Offer wages via jet room economics and the capture criterion.
Ignite via clipping with the incidence, then VP challengers (`Paycheck`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KH
open Supply PIT Emission Filter Lander _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place
open scoped _root_.Topology Ac

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H}
  {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I}

namespace Stay

variable (v : Stay h.plate U y)

abbrev award (r : I → Ribbon m.outpost S) : Paycheck.Award v.mac where
  X i _ A := h.plate.actor.wire (b.costumer.currency (v.r i).tray A)
  f i y A := (h.treasury (r i)).award (v.r i) y A

end Stay

variable [Serre.Available.{0}]

set_option backward.isDefEq.respectTransparency.types false in
structure Salary (v : Stay h.plate U y) (j : ℕ) {R : Province l}
    (site : Site R) (r : I → Ribbon m.outpost S) (n : ℕ) (a : ℚ) : Prop where
  target {W d k c} : 0 < d → (∀ᶠ i in U.f, d ≤ W i) → n ≤ k → 0 < c → c ≤ a →
    Paycheck.Target (v.test n k) n ((h.narrow W r).punch v.r)
      c (v.award r) (v.rate site) ((h.narrow W r).duo v.g c v.r)
  fee {W d k x z A t} : 0 < d → (∀ᶠ i in U.f, d ≤ W i) → n ≤ k →
    XP.Live v.g a x z → OrdMark (v.test n k) x A t →
    Tendsto (plateQuote (v.test n k) ⊤ (XP.brow (h.narrow W r) v.r z) A t)
      U.f (𝓝 (site.fare v.g v.t x z))
  incidence {W e flap lit x z A t} :
    (v.shoot W e flap).Booked v.f →
    XP.Live v.g a x z → OrdMark (v.test n n) x A t →
    let q := v.shoot W e flap
    let p := q.period H v.g (R.legend y j) v.t lit
    (p.coin A).Light (((v.award r).panel q.h z).on A) ((p.panel ((z : ℝ) • site.e)).on A)

variable (D : Daylight S) (H' : Legend.Patch l) (h : m.Warranty s l H)

/-- Wage law. -/
def Post : Prop :=
  ∀ {I : Type} {U : UFrame I} {y} {v : Stay h.plate U y}
    {j R} {site : Site R} {r n a standard},
    Canton D H' v j site r n a standard → Salary v j site r n a

/-- Campaign ignition and compatibility. -/
structure Runway : Prop where
  tranche {I : Type} {U : UFrame I} {d : Deck U} {y} {T : I → Terrain l y} {t f g r e} :
    Held (o := m.outpost) h.plate d T t f g r e →
    Tranche (o := m.outpost) D H' d T t f g r (h.narrow e)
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
