/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.SlopeBar
public import OAI.NumberTheory.RankCircuits.Collision.PitchPlay

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


open Prism Square Igneous Freeze VF ScaleSeq Por Assembly Window

variable [PlaceAPI]
variable {z : Archive} {F : Cab z} {ξ ε : ℝˢ} (R : Compass F ξ ε)

variable {R} {r : Grove} {S : Session R r}

/-- A hot slot pickup. -/
structure Pickup (S : Session R r) (n : ℤ) (s : Slot)
    {V : z.main.H.Obj} (c : Car V) where
  tag : r.Tag ε n s
  law : c.law = S.vane.μ
  mass : Size V.dim (ε*ε*ξ)
  h : ℝˢ
  thick : Size h ε
  gate : z.main.Y s r.p .canon ⟶ₕ V
  epi : gate.Surjective
  kills : (z.main.Y s r.p .canon).rollIm (z.main.G.res h) ≤ gate.ker
  slope : Slope V
  silent : slope.Silent c
  lag : ℝˢ
  nn : 0 ≤ lag
  limited : lag ≼ 1
  receives {u : r.tube z.main s h ⟶ₕ V} :
    u.comp (r.into z.main s h) = gate → (S.barCar tag thick).Passes c u
  delay {u : r.tube z.main s h ⟶ₕ V} :
    u.comp (r.into z.main s h) = gate →
      (S.slopeBar tag thick).flag.Via u (slope.flag.shift lag (by trop))

namespace Pickup
variable {n : ℤ} {s : Slot} {V : z.main.H.Obj} {c : Car V}
variable (A : Pickup S n s c)
include A

lemma sector : Sector ξ ε s := S.sector A.tag

lemma live : z.main.Live s := S.live A.tag

def read : CutMap (z.main.X s) V :=
  A.epi.cutMap.comp ((z.main.home s .canon).dye (r.has z))

def head := A.read.map (R.y s)

/-- Projected vote. -/
def output (P : Phrase) (a) := A.read.map (R.vote P s a)

/-- Template. -/
def template (P : Phrase) (a) := adjoin (A.read.map (R.spin P s a)) P.amp A.slope.flag

def drop : r.tube z.main s A.h ⟶ₕ V := A.gate.barDesc A.kills

lemma drop_spec : A.drop.comp (r.into z.main s A.h) = A.gate := by
  ext; simp [drop,Grove.into]

lemma passes : (S.barCar A.tag A.thick).Passes c A.drop := A.receives A.drop_spec

lemma read_cut (U) : A.read U = A.gate.image (z.main.paint s r.p .canon U) := rfl

lemma read_eq (X) :
    A.read.map X = A.passes.epi.push ((S.barInk s A.h).map X) := by
  ext1 t
  rw [CutMap.cut_map,A.read_cut,Hom.Surjective.cut_push,CutMap.cut_map]
  change _ = A.drop.image ((r.into _ _ _).image _)
  rw [← Hom.image_comp,A.drop_spec]
  rfl

lemma room : Room gS V := by
  constructor <;> rtrop [A.mass,R.arc,R.tangent]

lemma volume : (r.tube z.main s A.h).volumeUnit ≼ V.volumeUnit := by
  rw [(S.barCar A.tag A.thick).volume, c.volume,
      (S.ink_hom _ A.thick).total,z.main.dim_X A.live]
  unfold Slot.mu
  rtrop [A.mass,A.thick,R.arc,R.tangent,A.sector]

end Pickup
end OAI.NumberTheory.RankCircuits.Collision
