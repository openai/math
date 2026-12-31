module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Kettle
public import OAI.NumberTheory.Langlands.LatticeModifications.Saucer
import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Projection
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Charge
import OAI.NumberTheory.Langlands.LatticeModifications.Sides

/-!
# Fragrant invoices

Unary stamps (at sticker and symbolic wheel) produce a hot booth.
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


section
variable (R : Rig s o l) (x : Slab o l a U) (g : Dial l a)
  (W : I → ℝ) (k : Sticker I) (X : I → B.N.op)

abbrev scent : Actual s o I := (R.career x g W).radio ⟨k,X⟩

abbrev fig {j} (f : Fleck (venues x.T) j) (u : ℝ) : (scent R x g W k X).Cut :=
  fun i => Terrain.signet o (x.T i) f.blot (f.center i) u _

def Fragrant (axis : Face) (high : Qty → Prop) {j}
    (f : Fleck (venues x.T) j) (u : ℝ) (v : Portion U (R.fire x g W)) : Prop :=
  ∀ {k : Sticker I}, k.Focal (x.m.station U axis) → high k.fare → ∀ X,
    (scent R x g W k X).Clear U W x.T (fig R x g W k X f u) ∧
    Flask v k.fare k.bag ((scent R x g W k X).latch (fig R x g W k X f u))

end

local notation "K" => R.career x g W
local notation "M" => R.auto x g W
local notation "p" => R.fire x g W
local notation "tkt" => g.b.Invoice (venues x.T)

def Kettle.Fresh (y : Kettle R x g W) (ok : tkt → Prop) : Prop :=
  ∀ (d : tkt), ok d →
    Fragrant R x g W g.pair.fx g.highX d.left d.q.1 (y.left d) ∧
    Fragrant R x g W g.pair.fy g.highY d.right d.q.2 (y.right d)

local notation "sx" => ({(g.pair.x)} : Finset ℕ)
local notation "sy" => ({(g.pair.y)} : Finset ℕ)

lemma Festival.branch (fest : Festival R x g W) (hw : Hardware D R)
    (t : Buoy I B.N.op) (ord : x.Orders g t.toSticker) :
    ∀ᶠ i in U.f, ((K).radio t i).Branch ((t.bag i).onSlots sx) ((t.bag i).onSlots sy) := by
  have twin := fest.ready.good
  filter_upwards [(fest.crew (.inl rfl)).runs.sound,
    ord.cat twin, ord.1.allowed.valid, ord.1.plain] with i sd cat sub pl
  refine ⟨⟨hw.ready,hw.keyed,sd,hw.written _ sd,sub,pl⟩, cat,?_⟩
  have n : (x.m i).tray.Names := sd.1
  have ab : CatWords ((t.bag i).onSlots sx) ((t.bag i).onSlots sy) (t.bag i) := cat
  change Disjoint ((x.m i).tray.base ((t.bag i).onSlots sx)).slots
    ((x.m i).tray.base ((t.bag i).onSlots sy)).slots
  rw [n.slots_base (ab.left.trans sub), n.slots_base (ab.right.trans sub),
    Tokens.slots_onSlots,Tokens.slots_onSlots]
  exact (twin.bisects («p» := (K).st) rfl).disjoint.mono
    Finset.inter_subset_right Finset.inter_subset_right

lemma Kettle.Fresh.acoustic {y : Kettle R x g W} {ok : tkt → Prop} (h : y.Fresh ok)
    (fest : Festival R x g W) (hw : Hardware D R)
    (cement : Cement S o)
    (lx : GarnishLaw (K).st p sx sy) (ly : GarnishLaw (K).st p sy sx) :
    y.Acoustic ok := by
  intro t c high valid bill
  have ord : x.Orders g t.toSticker := ⟨valid.focal,high⟩
  have td := fest.tandem (buoy_valid fest.ready.xy valid.focal (hw.price.mp bill)).2
  have pr := (fest.crew (.inl rfl)).accepts valid bill
  refine ⟨pr,?_⟩
  intro d good
  have twin := fest.ready.good
  obtain ⟨ax,ay⟩ := h d good
  obtain ⟨cx,fx⟩ := ax (ord.left twin) (ord.left_high twin) t.aux
  obtain ⟨cy,fy⟩ := ay (ord.right twin) (ord.right_high twin) t.aux
  have branch := fest.branch hw t ord
  obtain ⟨v,foc,wheel⟩ :=
    Actual.Clear.pair (z := (K).radio t)
      («x» := Slots.words t.bag sx) (y := Slots.words t.bag sy)
      cx cy cement branch pr
  exact ⟨v,(K).vote_mix t sx sy pr.rate.ok lx ly td fx fy wheel,foc⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Oasis
