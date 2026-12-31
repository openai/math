module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Heat.On.HeatMap
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Volume
public import OAI.NumberTheory.Langlands.LatticeModifications.Rattle

/-!
# Price shift under exchange

A header includes the first-level model and the price change as a
vertical divisor, in actual price units. We index widths **always on
the old panel set** here.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open AG Ordnance

variable {R : Roster} {S : Shape R}

namespace Rattle

def Unheated (r : S.Rattle) (w : S.Panel → ℝ) : Prop :=
  ∀ (i) {a} (h : (r.tip i).info = some a), w (r.left h) = 0 ∧ w (r.right h) = 0

structure Hdr (r : S.Rattle) (A : Ordnance S) extends A.Heat where
  dye : (S.Panel → ℝ) →ₗ[ℝ] VDivR M.farm.param

namespace Hdr

variable {A : Ordnance S} {r : S.Rattle} (h : r.Hdr A)
variable {O P : Layer S} (X : A.Cell O)

def price : (S.Panel → ℝ) →ₗ[ℝ] EPicR h.M.special.gd :=
  h.M.farm.hrz + h.M.farm.cl ∘ₗ h.dye

def fee (hx : h.On X) : (S.Panel → ℝ) →ₗ[ℝ] VDivR X.farm.param :=
  hx.fee ∘ₗ h.dye

def right (hx : h.On X) : (S.Panel → ℝ) →ₗ[ℝ] EPicR X.farm.special.gd :=
  X.farm.hrz + X.farm.cl ∘ₗ h.fee X hx

lemma right_eq (hx : h.On X) (w) :
    h.right X hx w = hx.pull (h.price w) := by
  change _ + X.farm.cl (hx.fee _) = hx.pull (_ + _)
  rw [map_add, hx.cl,hx.hrz]; rfl


structure Valid : Prop extends h.toHeat.Valid where
  quiet {w} : r.Unheated w → h.dye w = 0
  weak {O : Layer S} (X : A.Cell O) (hx : h.On X) {w} :
    r.dst.PartialWidth (w ∘ r.perm.symm) →
      h.right X hx w ∈ X.farm.special.gd.weak
  cool : (∀ i, (r.tip i).info = none) → ∀ {O}, ∀ X : A.Cell O, h.On X

namespace Valid

variable {h X}

lemma quiet_fee (hv : h.Valid) (hx : h.On X)
    {w} (hw : r.Unheated w) :
    h.fee X hx w = 0 := by
  change hx.fee _ = 0
  rw [hv.quiet hw,map_zero]

lemma fee_trans (hv : h.Valid) (b : A.Body)
    (hx : h.On X) {Y : A.Cell P} (a : X.Arrow Y) (w) :
    h.fee Y (hx.next a) w = a.transplant.fee (h.fee X hx w) :=
  hx.trans_fee b hv.toValid a _

lemma right_trans (hv : h.Valid) (b : A.Body)
    (hx : h.On X) {Y : A.Cell P} (a : X.Arrow Y) (w) :
    h.right Y (hx.next a) w = EPicR.pull a.transplant.map (h.right X hx w) := by
  change _ + Y.farm.cl _ = EPicR.pull _ (_ + _)
  rw [hv.fee_trans b hx,(b.ok a).cl,map_add,b.pull_hrz]; rfl

lemma on_of_map (X : A.Cell O) (a : X.M.Map h.M)
    (hm : h.min ≤ O.level)
    (he : a.layer.e = 1)
    (ha : X.M.act.Equivariant h.M.act a.map) :
    h.On X := ⟨hm,a,he,ha⟩

lemma pull_right (hv : h.Valid) (b : A.Body)
    (hx : h.On X) (a : X.M.Map h.M) (he : a.layer.e = 1)
    (w) :
    EPicR.pull a.special.gdMap (h.price w) = h.right X hx w := by
  rw [hx.map_uniq b hv.toValid a he,h.right_eq]; rfl

end Valid
end Hdr
end Rattle
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

/-- Acceptable price shifters. -/
structure Kollege where
  accept {R : Roster} {S : Shape R} (r : S.Rattle) (A : Ordnance S)
    (h : r.Hdr A) : Prop

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
