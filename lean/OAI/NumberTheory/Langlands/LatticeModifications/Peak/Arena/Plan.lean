module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.Sky
public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Bill

/-!
# Pricing plan

For both versions of yaw: Sky and rational. Only fixed-aperture relaxations
required by annual billing.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open PIT Supply Wall Pillar Lab

namespace Arena
variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L} {k : v.Pick}

/-- Coordinates for annual billing. -/
structure Plan (v : Arena S B) (D : Type) [AddCommGroup D] where
  path : D →+ v.Sky
  head : Heading D v.m.Q.ι
  zone : Qty → D → Prop
  debit : v.m.Q.E → D
  clear (x b) : zone x b ↔ v.clear x (path b)
  bright (x b) : head.live x b ↔ v.bright x (path b)
  eff (b) : head.eff b ↔ (path b).1 = 0 ∧ (path b).2 ∈ v.m.Q.costs.E
  path_debit (d) : path (debit d) = ((0,d.val) : v.Sky)

def sky (v : Arena S B) : v.Plan v.Sky where
  path := .id _
  head := ⟨0,v.m.Q.cone,(fun b => b.1 = 0 ∧ b.2 ∈ v.m.Q.costs.E),v.bright⟩
  zone := v.clear
  debit d := ((0,d.val) : v.Sky)
  clear _ _ := .rfl
  bright _ _ := .rfl
  eff _ := .rfl
  path_debit _ := rfl

def sight (v : Arena S B) : v.Plan v.Yaw where
  path := v.horizon
  head := { v.head with eff := fun b => b.1.drift = 0 ∧ b.2 ∈ v.m.Q.costs.E }
  zone := v.m.zone
  debit := v.m.bill v.U
  clear x b := (v.horizon_clear x b).symm
  bright x b := (v.horizon_bright x b).symm
  eff _ := .rfl
  path_debit _ := rfl

variable {D : Type} [AddCommGroup D] (p : v.Plan D)

lemma Plan.eff_debit (d) : p.head.eff (p.debit d) := by
  rw [p.eff,p.path_debit]
  exact ⟨rfl,d.2⟩

namespace Month
variable (a : Month P k)

-- notation taking a first
def recipe (a : Month P k) (p : v.Plan D) : Bakery.Recipe a.q D where
  aperture := (AddMonoidHom.fst _ _).comp p.path
  fee := a.fee.comp ((AddMonoidHom.snd _ _).comp p.path)
  zone := p.zone

def bill (a : Month P k) (p : v.Plan D) : Bakery.Bill (a.recipe p) v.m.Q where
  price := a.price
  label := v.ray.comp ((AddMonoidHom.id _).prodMap p.path)
  debit := p.debit

@[instance_reducible] def booth (a : Month P k) (p : v.Plan D) : Office v.machine D :=
  Bakery.Recipe.office (v := (P.office k).toViewer) (a.recipe p)

namespace Valid
variable {a} (h : a.Valid)
include h

lemma fits {x b} (g : v.m.Good) (l : v.bright x b) {u} (e : v.wide.here x ≤ u) :
    a.price.Fits (v.ray (u,b)) :=
  let r := l.robust g e
  a.price.of_silver (h.wide (g.wide r).1) (g.silver r)

lemma width (u b) :
    a.price.width (v.ray (u,p.path b)) = (a.recipe p).z u b := (h.shape ..).symm

lemma recipe (lanes : v.m.HasLanes) (g : v.m.Good) : (a.recipe p).Valid p.head where
  white hx := ((p.clear _ _).mp hx).white g lanes
  valid hx :=
    let hy := (p.clear _ _).mp hx
    h.tiler.valid (fun _ => hy.2.2)
  wide hx u hu := by
    have hy := (p.clear _ _).mp hx
    refine ⟨(h.active _).mpr hy.pos, ?_⟩
    rw [h.shape]
    exact h.wide (hy.wide hu.1).1
  live hx := by
    have hy := (p.bright _ _).mp hx
    refine ⟨(p.clear _ _).mpr (hy.clear g), fun u hu => ?_⟩
    rw [← h.width]
    exact h.tiler.live (h.fits g hy hu.1)
  relief hd :=
    let e := (p.eff _).mp hd
    ⟨e.1,h.tiler.nonneg.mpr (v.m.Q.costs.eff ⟨_,e.2⟩).effective⟩

lemma bill (g : v.m.Good) : (a.bill p).Valid p.head where
  tiler := h.tiler
  width := h.width p
  fee _ _ := rfl
  fits hx _ hu := h.fits g ((p.bright _ _).mp hx) hu.1
  relief d := by
    change v.ray (0,p.path (-p.debit d)) = _
    rw [map_neg,p.path_debit,sky_relief]
  eff := p.eff_debit

lemma cut (b c) : (a.recipe p).duo.cut b c =
    P.cut k (p.path b).1 (p.path b).2 c := by
  cases c
  · exact h.high ..
  · exact h.low ..

lemma duo : (a.recipe v.sight).duo = (P.office k).duo :=
  congrArg (Duplex.mk (v.m.zone (U:=v.U))) (funext fun b => funext fun c => h.cut v.sight b c)

lemma office : a.booth v.sight = P.office k :=
  congrArg (Office.mk (P.office k).toViewer) h.duo

end Valid
end Month
end Arena
end OAI.NumberTheory.Langlands.LatticeModifications.Peak
