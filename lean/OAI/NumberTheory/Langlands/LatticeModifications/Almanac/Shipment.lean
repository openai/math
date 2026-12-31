module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mission
public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Swatch
public import OAI.NumberTheory.Langlands.LatticeModifications.KitRep.Library
import OAI.NumberTheory.Langlands.RankPP.Transport
import OAI.NumberTheory.Langlands.TensorPP.PPBasic

/-!
# Shipments

Pairs of Sigil words concatenating to a third. Transport on any WireSys
on the Backdrop via physical library multiplication, in particular to
read a cut at the full word as a swatch or physical rectangle.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Almanac

open Supply
open scoped Ac

@[ext] structure Shipment where
  x : Sigils
  y : Sigils
  w : Sigils

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F}

namespace Shipment
variable (s : Shipment)

/-- Files may be invalid on bad years. -/
abbrev Sound : Prop := CatWords s.x s.y s.w

section
variable (B) (S)

abbrev wire := B.wire S s.x ⊗ₒ B.wire S s.y

/-- Library multiplication (zero if unsound). -/
def mul : Mor (s.wire B S) (B.wire S s.w) :=
  (B.rep.lib (S.chassis.brocade B.rates Badge.chip (fun i => zoomMicro i.2) ⊤)).mul s.x s.y s.w

def iso (h : s.Sound) : IsoA (s.wire B S) (B.wire S s.w) :=
  B.rep.stackMul _ h

lemma mul_eq (h : s.Sound) : s.mul B S = (s.iso B S h).hom :=
  B.rep.lib_mul _ h

end

variable (S) (W : WireSys B.N)

def load : W.pred (s.wire B S) → B.Cuts S W s.w := W.map (s.mul B S)

def unload : B.Cuts S W s.w → W.pred (s.wire B S) := W.pre (s.mul B S)

def freight (x : B.Cuts S W s.x) (y : B.Cuts S W s.y) : B.Cuts S W s.w :=
  s.load S W (W.ten.rect x y)

abbrev Swatch (z : B.Cuts S W s.w) := Slot.Swatch (s.unload S W z)

/-- Transport through a sound shipment. -/
def order (h : s.Sound) : W.pred (s.wire B S) ≃o B.Cuts S W s.w :=
  W.iso (s.iso B S h)

variable {s}

lemma load_eq (h : s.Sound) (x) : s.load S W x = s.order S W h x := by
  rw [load,s.mul_eq B S h]
  rfl

lemma unload_eq (h : s.Sound) (x) : s.unload S W x = (s.order S W h).symm x := by
  rw [unload,s.mul_eq B S h, ← W.map_inv]
  rfl

lemma rk_load (h : s.Sound) (x) : rk (s.load S W x) = rk x := by
  rw [load,s.mul_eq B S h]
  exact W.rk_map_hom ..

lemma load_unload (h : s.Sound) (x) : s.load S W (s.unload S W x) = x := by
  rw [load_eq S W h, unload_eq S W h, OrderIso.apply_symm_apply]

lemma unload_load (h : s.Sound) (x) : s.unload S W (s.load S W x) = x := by
  rw [unload_eq S W h, load_eq S W h, OrderIso.symm_apply_apply]

lemma rk_unload (h : s.Sound) (x) : rk (s.unload S W x) = rk x := by
  rw [← rk_load S W h, load_unload S W h]

lemma swatch_freight (h : s.Sound) (x y) :
    s.Swatch S W (s.freight S W x y) := by
  rw [Swatch, freight, unload_load S W h]
  exact Slot.Swatch.rect ..

lemma swatch_bot (h : s.Sound) : s.Swatch S W ⊥ := by
  rw [Swatch, unload_eq S W h, map_bot, ← W.ten.cyl_bot]
  exact Slot.Swatch.cyl ..

lemma Swatch.sup {x y} (h : s.Sound) (hx : s.Swatch S W x) (hy : s.Swatch S W y) :
    s.Swatch S W (x ⊔ y) := by
  rw [Swatch, unload_eq S W h] at hx hy ⊢
  rw [map_sup]
  exact Slot.Swatch.sup hx hy

variable (s)

lemma freight_mono {x y x' y'} (hx : x ≤ x') (hy : y ≤ y') :
    s.freight S W x y ≤ s.freight S W x' y' :=
  W.map_mono _ (W.ten.rect_mono hx hy)

end Shipment

theorem shipment_freight_rel {I : Type} (S : FieldSetup F)
    {W : WireSys B.N} {T : I → WireSys B.N} {U : UFrame I}
    {g : W.Junction T} (h : g.Valid U) (s : Shipment)
    {x y x' y'} (hx : g.rel x x') (hy : g.rel y y') :
    g.rel (s.freight S W x y) (fun i => s.freight S (T i) (x' i) (y' i)) :=
  h.map _ (h.rect hx hy)

variable [GenericKit.{0}]
  {o : Outpost B} {l : S.Scope o.p} {y : ℕ → S.QuakeShape} {I : Type}
variable {T : I → WireSys B.N} {r : Mission.Run T o l y} {U : UFrame I}

abbrev Shipment.actual (S : FieldSetup F) (s : Shipment) (o : Outpost B)
    (x : o.Cuts S s.x) (y : o.Cuts S s.y) : o.Cuts S s.w :=
  s.freight S o.sys x y

theorem takes_freight (h : r.Works U) (s : I → Shipment)
    {x y x' y'} (hx : r.Takes U x x') (hy : r.Takes U y y') :
    r.Takes U (w := fun i => (s i).w)
      (fun i => (s i).freight S (T i) (x i) (y i))
      (fun j => (s j.1).actual S o (x' j) (y' j)) := by
  filter_upwards [h,hx,hy] with i hi hxi hyi
  exact shipment_freight_rel S hi _ hxi hyi

end OAI.NumberTheory.Langlands.LatticeModifications.Almanac
