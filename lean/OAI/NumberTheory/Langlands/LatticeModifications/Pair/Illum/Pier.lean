module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.StarFinder.Screens
public import OAI.NumberTheory.Langlands.LatticeModifications.CipherWind
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Packet
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast

/-! # Full-price pier -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open DG _root_.CategoryTheory Probe

section
variable {T A B : Type*} [Category* T] [Category* A] [Category* B] {G : Graph}
  {g : G.Rep (T ⥤ B)}

def regauge {R : Roll G T A} {Y : A ⥤ B}
    (x : (R.post Y).Frame g)
    (f : ∀ i, ∀ {x y}, (x ⟶ y) → (R.obj i x ⟶ R.obj i y))
    (hf : ∀ i, ∀ {x y} (k : x ⟶ y), R.live i x → R.live i y → R.map i k = f i k) :
    (({R with map := f} : Roll G T A).post Y).Frame g where
  vertex i :=
    {iso := (x.vertex i).iso
     naturality := fun k a b => ((x.vertex i).naturality k a b).trans
       (congrArg (fun q => _ ≫ Y.map q) (hf i k a b))}
  naturality := x.naturality
end

variable {I : Type} [Serre.Available.{0}]
variable (f : Starlight) (U : UFrame I) (F : Face) (m : f.records I)
    (s : ℕ → ℕ) (c : Seal.Mode)
local notation "O" => f.bare U F m c
local notation "B" => Objective.fol (f.bare U F m c)

/-- A full price anchor in working condition. -/
structure Pier where
  p : (f.years I).Buttons
  age : (f.years I).Grown U p s F m
  ruler : Ruler ((f.years I).machine m) Idle (Line ℚ (F.degrees s))
  valid : (Abacus.mk (B).bill.stamp ruler).Valid (B).bill (F.window F) 1 (.id _)

namespace Pier
variable {f U F m s c} (p : Pier f U F m s c)

abbrev raw := Abacus.mk (B).bill.stamp p.ruler
abbrev roll := p.raw.roll (B).bill
abbrev tr := p.valid.calibrated.pencil

abbrev path (F : Face) (s) (w : Qty) := bundle (F.degrees s) (F.pack w)

variable {w : Qty}

lemma hits (h : F.supports w) : (O).w (p.tr.f.obj (path F s w)) = w := by
  apply ((O).edict.ok_iff.mp (p.tr.f.obj (path F s w)).ok).approaches.supports.extend_pack.symm.trans
  apply Eq.trans _ h.extend_pack
  apply congrArg _
  apply (p.valid.calibrated.label _).trans
  rw [Lab.Stencil.label,F.window_mat]
  change 0 + F.pack (F.extend (F.pack w)) = F.pack w
  rw [zero_add,h.extend_pack]

@[instance_reducible]
def eye (h : F.White w) : (O).all.Eye :=
  ⟨_,p.tr.rank (F.pack w),by rw [p.hits h.supports]; exact ⟨h,trivial⟩⟩

lemma width (h : F.White w) : (p.eye h).w = w := p.hits h.supports

variable [DayLaw]

lemma high : p.roll.High :=
  p.valid.high p.age.choose_spec.prod.toStocked F.window_enters

variable [CastLaw] [Db.Law] [RoofLaw] (a : StarFinder f U F m c)

abbrev lamp := a.flashLight p.tr
def bridge : Light.Frame (p.lamp a) (p.roll.post a.coin.up) (O).gen :=
  regauge (a.reelFrame p.tr) p.roll.map
    (fun i {x y} g => p.age.choose_spec.prod.toStocked.cast.map i
      (p := p.tr.f.obj x) (q := p.tr.f.obj y) (p.valid.calibrated.go g))

abbrev payment (t) := paidCell a.coin (p.lamp a) t
abbrev gaze (t) := a.focus.Γ (p.tr.f.obj t)

lemma shines [CanvasLaw] :
    Light.Shines (p.lamp a) (O).L (F.window F) (O).venue.P.price 1 :=
  p.age.choose_spec.prod.valid.shines c a.ready.tails.toGood _

end Pier

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
