module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Sight

/-!
# Visibility API: mathematical statements on raw years

`Visibility` packages the two steps:

* Gate (passive satellite pulse): colength estimate using any partition,
  simultaneous over all inputs `X` as well as windows and slits.
* Lift (pulse through peak endpoint): pure charge width `W`; a column per
  cell. Landing guaranteed for any partition; for any input `X`,
  near-full colength if subdivision is sufficiently fine. This allows an
  outer limit for simultaneous estimates, with `X` still quantified over
  *fixed* inputs.

The two mass parameters in Lift: `g.mass Ω l.a` (nominal from slot
packing), `S` (target which controls battery scaling). `S` may be chosen
larger, say when target aperture is fixed but the meter actually uses a
slightly smaller aperture `l.a`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris
open Filter
open scoped Ac

variable {Z M I : Type} {d : Desk I}

structure Powered (Y : Cord d) (S : ℝ) (D E : Cord d) : Prop where
  battery : Tariff.Battery D
  unit : ∀ᶠ i in d.U.f, E.unit i = 1 / (S * Y.unit i)
  rank : ∀ᶠ i in d.U.f, (d.g i).rank (E.wire i) = E.unit i

structure GatePulse (Y : Cord d) where
  D : Cord d
  E : Cord d
  val : D.Arr (Y*E)

namespace GatePulse

variable {Y : Cord d} (p : GatePulse Y)

def plug (X : Cord d) : (X*p.D).Arr (X*Y*p.E) :=
  fun i => X.wire i ◁ₐ p.val i ≫ₐ (tAssoc ..).inv

variable (g : Country Z M) [GeneralizedBooleanAlgebra M]

/-- Preimage test for invisibility in every cell, with a delay
of `W-b` (slit width `b`). -/
def bad {X : Cord d} (r : Tariff (Z × Z) (X*Y)) {Ω : M}
    (π : Finpartition Ω) (a N W b : ℝ) : (X*p.D).Cut :=
  (X*p.D).peel (W-b) (π.parts.inf fun c =>
    (X*p.D).pre _ (p.plug X)
      ((X*Y).frame p.E (r.mask g c a N ⊔ (X*Y).slice W)))

structure Bright (q : Tariff Z Y) (Ω : M) (δ a : ℝ) : Prop where
  powered : Powered Y (g.mass Ω a) p.D p.E
  shines {X : Cord d} (x : ℝ) (t : Tariff Z X) (r : Tariff (Z × Z) (X*Y))
    (ready : GateReady g a x t q r)
    (W b ε : ℝ) (hb : 0 < b) (hbW : b ≤ W) (he : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ π : Finpartition Ω,
      d.bill (b * (1-δ) * g.gross x - ε) ≤ (X*p.D).loss ⊤ (p.bad g r π a N W b)

end GatePulse

variable [GeneralizedBooleanAlgebra M]

structure LiftPulse (l : LiftSeed Z M d) where
  D : Cord d
  E : Cord d
  val : M → D.Arr (l.V*l.Y*E)

namespace LiftPulse

variable {l : LiftSeed Z M d} (g : Country Z M) (p : LiftPulse l)
  {X R : Cord d}

/-- Multiplication by the pulse for cell `c`. -/
def plug (m : (X*l.V).Arr R) (c : M) : (X*p.D).Arr (R*l.Y*p.E) :=
  fun i => Palet.plug (p.val c i)
    ((tAssoc ..).inv ≫ₐ m i ▷ₐ l.Y.wire i)

variable (r : Tariff (Z × Z) (R*l.Y)) (m : (X*l.V).Arr R)

def Lands (c : M) : Prop :=
  (R*l.Y*p.E).Below ((X*p.D).send _ (p.plug m c) ⊤)
    ((R*l.Y).frame p.E (r.mask g c l.a l.T))

def bad {Ω : M} (π : Finpartition Ω) : (X*p.D).Cut :=
  π.parts.inf fun c =>
    (X*p.D).pre _ (p.plug m c)
      ((R*l.Y).frame p.E (r.mask g c l.J l.T))

end LiftPulse

structure Lifts (g : Country Z M) (l : LiftSeed Z M d)
    (Ω : M) (S : ℝ) (p : Finpartition Ω → LiftPulse l) : Prop where
  powered (π) : Powered l.Y S (p π).D (p π).E
  lands {X R : Cord d} (x : ℝ) (q : Tariff Z X) (t : Tariff Z R)
    (r : Tariff (Z × Z) (R*l.Y)) (m : (X*l.V).Arr R)
    (ready : LiftReady g l x q t r m)
    (π : Finpartition Ω) (c) (hc : c ∈ π.parts) : (p π).Lands g r m c
  shines {X R : Cord d} (x : ℝ) (q : Tariff Z X) (t : Tariff Z R)
    (r : Tariff (Z × Z) (R*l.Y)) (m : (X*l.V).Arr R)
    (ready : LiftReady g l x q t r m)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ π in atBot,
      d.bill (g.mass Ω l.a / S * l.W * g.gross x - ε) ≤
        (X*(p π).D).loss ⊤ ((p π).bad g r m π)

class Visibility : Prop where
  gate {Z M I : Type} [GeneralizedBooleanAlgebra M] {d : Desk I}
    (hd : d.Open) {g : Country Z M} {K : ℝ} (hg : g.Sunny K)
    (Ω : M) (ha : 0 < g.area Ω)
    (δ : ℝ) (hδ : 0 ≤ δ) (hΩ : g.spoil Ω δ)
    (a y : ℝ) (hap : 0 < a) (hy : K*a ≤ y) {Y : Cord d}
    (q : Tariff Z Y) (hq : q.Satellite g y) :
    ∃ p : GatePulse Y, p.Bright g q Ω δ a
  lift {Z M I : Type} [GeneralizedBooleanAlgebra M] {d : Desk I}
    (hd : d.Open) {g : Country Z M} {K : ℝ} (hg : g.Sunny K)
    (l : LiftSeed Z M d) (hl : l.Valid g K)
    (Ω : M) (S : ℝ) (hS : 0 < S) (h : g.mass Ω l.a ≤ S) :
    ∃ p, Lifts g l Ω S p

end OAI.NumberTheory.Langlands.LatticeModifications.Iris
