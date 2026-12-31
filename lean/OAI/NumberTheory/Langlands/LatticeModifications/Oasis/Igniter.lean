module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Empire
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Cement
public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Activate
import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Gemstones
import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Engine

/-!
# Constructing an empire using gem pricing
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oasis

open Stereo Almanac Supply Cuisine Tide PIT Anchor Filter _root_.Topology
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {G : Foundry B S} {s : G.Shop}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  {I : Type} {U : UFrame I}
  {D : Daylight S} {R : Rig s o l} {x : Slab o l a U} {g : Dial l a} {W : I → ℝ}


def Tools (R : Rig s o l) (x : Slab o l a U) (g : Dial l a) (W : I → ℝ) :=
  let s := (R.career x g W).st
  let p := R.fire x g W
  let X : Finset ℕ := {g.pair.x}
  let Y : Finset ℕ := {g.pair.y}
  PeelRect s p X Y ∧ GarnishLaw s p X Y ∧ GarnishLaw s p Y X

omit [VelocityKit] in
lemma Kettle.grids (tbox : Tools R x g W) {m : Kettle R x g W}
    (spicy : m.Spicy (fun d => d.Valid U)) (fest : Festival R x g W) :
    m.Grids := by
  intro d good q A r B hx hy a b X Y ex ey
  let s := (R.career x g W).st
  have t := fest.ready.good
  obtain ⟨sx,sy⟩ := spicy d good
  rw [← t.fx] at sx a
  rw [← t.fy] at sy b
  obtain ⟨_,fx⟩ := (sx.change s.starts).flavor a.white hx.2
  obtain ⟨_,fy⟩ := (sy.change s.starts).flavor b.white hy.2
  have a' := change_swarm s.starts a
  have b' := change_swarm s.starts b
  exact tbox.1 a' b' X Y _ _ fx fy ex ey

structure Igniter (D : Daylight S) (R : Rig s o l) (g : Dial l a) : Prop where
  gate : Gate D R g
  cement : Cement S o
  tools {I : Type} {U : UFrame I} {x : Slab o l a U} {W : I → ℝ} :
    x.Licensed D R.ask g → Running U W → Tools R x g W
  can {I : Type} {U : UFrame I} {x : Slab o l a U} {W : I → ℝ} :
    x.Licensed D R.ask g → Running U W → CanCook R x g W
  freight {I : Type} {U : UFrame I} {x : Slab o l a U} {W : I → ℝ} :
    x.Licensed D R.ask g → Running U W →
      Hauls (R.career x g W).st (R.fire x g W) g.pair

namespace Igniter
variable (h : Igniter D R g)
include h

private lemma steam (lic : x.Licensed D R.ask g) (run : Running U W)
    {m : Kettle R x g W} {ok} (spice : m.Spicy ok) (fresh : m.Fresh ok) :
    m.boilers.Steam ok := by
  have fest := (h.gate.opens lic).festival run
  have t := h.tools lic run
  exact Kettle.steam fest spice (fresh.acoustic fest h.gate.hw h.cement t.2.1 t.2.2)

lemma fire (lic : x.Licensed D R.ask g) (run : Running U W)
    {m : Gem R x g W} (v : m.Valid) :
    m.boilers.Steam (fun d => d.Valid U) ∧ m.kettle.Grids := by
  obtain ⟨spice,fresh⟩ := kettle h.gate lic run (h.can lic run) v
  have fest := (h.gate.opens lic).festival run
  have t := h.tools lic run
  exact ⟨h.steam lic run spice fresh, Kettle.grids t spice fest⟩

lemma engine : EngineRoom D R g := by
  intro I U x W lic run
  obtain ⟨_,v⟩ := gem h.gate lic run
  exact ⟨⟨_,(h.fire lic run v).1⟩,h.freight lic run⟩

lemma empire (r : Reign D R g) : Empire D R g where
  toReign := r
  workshop lic run := {
    can := h.can lic run
    gem := gem h.gate lic run
    grids v := (h.fire lic run v).2
    bylaw v := r.bylaw lic run (h.fire lic run v).1
  }


omit h in
def Abroad (D : Daylight S) {T : I → Terrain l fun _ => a} (d : g.b.Plaint (venues T)) (U : UFrame I) :=
  ∃ r, D.horizon r g.K g.σ ≤ g.hi ∧
    Banner.Plaint.Valid (b := {g.b with root := r}) ⟨d.port,d.q,d.c⟩ U

/-- Equal spend even jointly at different (horizon-cleared) nodes. -/
lemma equal_spend (lic : x.Licensed D R.ask g) (run : Running U W)
    {k k'} (ord : x.Orders g k) (ord' : x.Orders g k') (e : k.fare = k'.fare)
    {A : Type} (d : A → g.b.Plaint (venues x.T))
    (valid : ∀ j, Abroad D (g := g) (d j) U)
    (rat : ∀ j, FareRat (d j).q) (n : Finset A) :
    Tendsto (fun i => Crest.spend U (x.book o g k) W d n i -
      Crest.spend U (x.book o g k') W d n i) U.f (𝓝 0) := by
  obtain ⟨_,spice,fresh⟩ := kettle_of_warm (ok := fun t => Abroad D (g := g) t.plaint U)
    h.gate lic run (h.can lic run) fun t ht => by
      obtain ⟨_,hz,v⟩ := ht
      exact lic.pass.approval.foreign t hz v
  exact (h.steam lic run spice fresh).equal_spend h.gate.hw ((h.gate.opens lic).festival run)
    (h.freight lic run) ord ord' e d n (fun j _ et => et ▸ valid j) rat

end Igniter

end OAI.NumberTheory.Langlands.LatticeModifications.Oasis
