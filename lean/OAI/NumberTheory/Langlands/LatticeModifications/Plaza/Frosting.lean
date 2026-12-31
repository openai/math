module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Winter
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Vista
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Season
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Tally

/-!
# Earlier pricing

Interface. Putting the one-slot pricing policy (`Winter`) to work.

* Use the source-to-target arrow for an earlier comparison
  (palette or pad change).
* Pull qualification, earning claims on the pulled charge.
* In X, even earn a qualification from a marker premise itself.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

open ArithmeticIntersections Arith Supply Solo DG Emission Pair Illum
open Exchange Glacier Borealis _root_.CategoryTheory Cryos

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}] [Db.Law]
  {W : Palace S}

namespace Station

variable {I : Type} {U : UFrame I} (H : Station W U)

/-- Arrow from another pad into H's pad. -/
abbrev pricingWalk (c : Seal.Mode) (B : Face) (i : (H.star.S.theme I).Pad U) :=
  (bareDepot _ c).walk (H.star.years I) (H.p.patch I) B H.P.face i H.i

omit [VelocityKit.{0}] [Db.Law] in
lemma walk_petalEntry_eq_rankProxy (c : Seal.Mode) (A B : Face) (i) :
    H.pricingWalk c A i ≫ H.petalEntry c A B = H.p.rankProxy c A B i H.i := rfl

/-- Qualification for the palette and pad in this station. -/
abbrev FrozenCharge (c : Seal.Mode) (B : Face) :=
  Frozen H.star c H.p.ask B H.P.face H.i

/-- Pricing credentials at a vertex with service. -/
structure Pricing (D : Daylight S) (r : Wall.Reservoir) (c : Seal.Mode) : Prop where
  entry {A B : Face} (s : B = H.F ∨ B = H.G) (t : H.p.Thin A B) :
    Winter H.star c H.p.ask A B H.P.face H.i H.i (H.petalEntry c A B)
  walk {B : Face} (s : B = H.F ∨ B = H.G) {i : (H.star.S.theme I).Pad U}
    (fit : (H.p.patch I).Fits ⊤ B H.P.face i) (eq : i.tempo = H.i.tempo) :
    Winter H.star c H.p.ask B B H.P.face i H.i (H.pricingWalk c B i)
  walk_shows {B : Face} (s : B = H.F ∨ B = H.G) {i : (H.star.S.theme I).Pad U}
    (fit : (H.p.patch I).Fits ⊤ B H.P.face i) (eq : i.tempo = H.i.tempo)
    {z} (hz : z ∈ B.cone.tube) :
    (H.pricingWalk c B i).Shows ((SavedVenue H.star c B i).P.price z)
      ((H.petalVenue c B).P.price z) 1
  award {e : H.spool} (x : H.X c e) {p : H.Pulse} {v : ℝ} {χ} :
    H.Clear D r true p → Maker (H.P.seat.lights p.o I) U H.F H.a H.recd c H.m v χ →
    H.FrozenCharge c H.F χ
  counts {B : Face} (s : B = H.F ∨ B = H.G) {χ} :
    H.FrozenCharge c B χ → Counts H.star U B H.recd c χ
  ofGale {B : Face}
    {N : Ac.{0}} [Tensor N] [Abel N] [Measured N] [TensorMeasured N]
    {j : TFun N H.star.H} {n}
    {e : H.spool} {wide} (x : Bare e B H.recd c wide) {χ} :
    j.HC → Gale H.star c H.p.ask B H.P.face H.i j χ n → Attractive H.bank x χ

end Station

structure Frosting (W : Palace S) (r : Wall.Reservoir) (D : Daylight S) : Prop where
  issues (vase : Vase W r D)
    {I : Type} {U : UFrame I} {H : Station W U} {C}
    (h : H.Serves D r C) {c : Seal.Mode} (up : c.up) :
    H.Pricing D r c

namespace Station

variable {I : Type} {U : UFrame I} {H : Station W U} {c : Seal.Mode} {e : H.spool}
    {D : Daylight S} {r : Wall.Reservoir} {B : Face}

lemma Pricing.ofCast (p : H.Pricing D r c) (x : H.X c e)
    {a : H.Pulse} {χ} (k : H.Clear D r true a) (l : H.Cast c a χ) :
    H.FrozenCharge c H.F χ :=
  p.award x k l

lemma Pricing.ofFrozen (p : H.Pricing D r c) (s : B = H.F ∨ B = H.G)
    {wide} (x : Bare e B H.recd c wide) {χ} (h : H.FrozenCharge c B χ) :
    Attractive H.bank x χ := by
  intro z hz _ _ _ _ _ _ fit
  let t := p.counts s h x.finder x.mount x.isOpen x.lens hz fit
  obtain ⟨_, pos, b⟩ := t.cap
  exact ⟨_, t.pay pos b⟩

variable (H)
omit [VelocityKit.{0}]

lemma lit_when_priced {wide} (x : Bare e B H.recd c wide) {χ}
    (m : Magnetic x) (h : Attractive H.bank x χ) :
    Deal.Lit H.bank x.hall χ := by
  obtain ⟨z, hz, _, _, _, _, a, _, fee, good⟩ := m
  exact ⟨_, good, h z hz a fee⟩

lemma charge_when_lit {wide} (x : Bare e B H.recd c wide) {χ : x.hall.cat → ℂ}
    (h : Deal.Lit H.bank x.hall χ) :
    IsCharge χ := by
  obtain ⟨_, _, _, a, b⟩ := h
  intro _ _ _ p
  exact Complex.ext (a.range.1 p) (b.range.1 p)

end Station
end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
