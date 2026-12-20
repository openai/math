/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Carrier
public import OAI.NumberTheory.RankCircuits.SQ.Transfer.Profile
public import OAI.NumberTheory.RankCircuits.SQ.Transfer.Drop
public import OAI.NumberTheory.RankCircuits.Lens.LensAt

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.SQ.Setup

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees

variable {z : Station} (k : Setup z)

/-- High pixel. -/
def glint (s : Slot) (Z : k.space.Sub) (i : k.Rix) : (k.node s i).Sub :=
  (k.hi s i).image (z.paint k.B (k.prime i) .canon Z)

@[legal] theorem legal_glint : Legal k.glint := by unfold glint; legal

theorem scan_glint (s) (Z) : k.scan s Z = Sub.pi (k.glint s Z) := by
  unfold scan Correction.Port.read
  apply congrArg Sub.pi
  funext i
  exact congrArg (k.hi s i).image
    (congrFun (z.slot_red (M := .canon) k.live_B (k.has i) k.B.mu z.valid_canon) Z)

namespace Sail

theorem invertible {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X : C.Obj} {f g : X ⟶ₕ X}
    (e : f.comp g = Hom.id _) : f.Bijective :=
  Hom.Surjective.bijective (fun _ y => ⟨g y, by simpa using Hom.congr e y⟩) le_rfl

theorem act_powMat (s : Slot) (i d) : (k.act s i (z.powMat k.p₀ d)).Bijective :=
  invertible (g := k.act s i (z.powMat k.p₀ (-d))) (by
    rw [← k.act_mul s (k.drop_act_int i _) (k.drop_act_int i _),
      ← z.powMat_add, add_neg_cancel, z.powMat_zero, k.act_one])

theorem paint_top {p} (hp : z.Has p) (s : Slot) :
    z.paint s p .canon ⊤ = ⊤ :=
  (z.home s .canon).red_top hp

theorem scan_top (s) : k.scan s ⊤ = ⊤ := by
  rw [k.scan_glint, show k.glint s ⊤ = fun _ => ⊤ from funext fun i => by
    rw [glint, paint_top (k.has i)]; exact (k.hi_surj ..).range]
  exact Sub.pi_top

variable {k} {s : Slot} (hs : k.Sail s)
include hs

theorem tuned_surj (i) : (k.tuned s i .canon).Surjective := by
  rw [k.tuned_canon hs.live]
  exact (act_powMat ..).2.comp (k.lo_surj hs.live i)

theorem read_top : k.read s ⊤ = ⊤ := by
  rw [read, show k.pixel s ⊤ = fun _ => ⊤ from funext fun i => by
    rw [pixel, paint_top (k.has i)]; exact (hs.tuned_surj i).range]
  exact Sub.pi_top

variable {i : k.Rix}

open Station HitSide

theorem pixel_dim (h : k.Hit s i) (U) :
    (k.pixel s U i).dim = (z.lensLowAt .hi s k.B (k.prime i) U).dim := by
  rw [pixel, k.tuned_canon hs.live, Hom.image_comp, (act_powMat ..).1.dim_image]
  unfold lensLowAt lensLow lensObj
  rw [hs.tile h]; rfl

theorem pixel_leak (h : k.Hit s i) (U V) :
    (k.pixel s U i).leak (k.pixel s V i) =
      (z.lensLowAt .hi s k.B (k.prime i) U).leak (z.lensLowAt .hi s k.B (k.prime i) V) := by
  rw [pixel, pixel, k.tuned_canon hs.live, Hom.image_comp, Hom.image_comp,
    (act_powMat ..).1.leak_image]
  unfold lensLowAt lensLow lensObj
  rw [hs.tile h]; rfl

theorem glint_dim (h : k.Hit s i) (Z) :
    (k.glint s Z i).dim = (z.lensHighAt .hi s k.B (k.prime i) Z).dim := by
  unfold lensHighAt lensHigh lensObj
  rw [hs.tile h, hi_high, Plates.hiOn, z.resY_self k.live_B (k.has i) z.valid_canon, Hom.comp_id]
  rfl

theorem glint_leak (h : k.Hit s i) (Z W) :
    (k.glint s Z i).leak (k.glint s W i) =
      (z.lensHighAt .hi s k.B (k.prime i) Z).leak (z.lensHighAt .hi s k.B (k.prime i) W) := by
  unfold lensHighAt lensHigh lensObj
  rw [hs.tile h, hi_high, Plates.hiOn, z.resY_self k.live_B (k.has i) z.valid_canon, Hom.comp_id]
  rfl

theorem node_lens (h : k.Hit s i) :
    k.node s i = z.lensObj .hi s k.B (k.prime i) := by
  unfold lensObj; rw [hs.tile h]; rfl

omit hs
variable (k)

theorem off_dim (h : ¬ k.Hit s i) (V : (k.node s i).Sub) : V.dim = 0 :=
  le_antisymm ((V.dim_le).trans (k.miss_dim h).le) V.dim_nonneg

theorem off_leak (h : ¬ k.Hit s i) (U V : (k.node s i).Sub) : U.leak V = 0 := by
  rw [Sub.leak, off_dim k h, off_dim k h, sub_self]

variable (s)

theorem screen_sum : (k.screen s).dim = Scale.sum fun i => (k.node s i).dim :=
  Obj.dim_pi (k.node s)

theorem read_sum (U) : (k.read s U).dim = Scale.sum fun i => (k.pixel s U i).dim :=
  Sub.dim_pi (k.pixel s U)

theorem scan_sum (Z) : (k.scan s Z).dim = Scale.sum fun i => (k.glint s Z i).dim := by
  rw [k.scan_glint]; exact Sub.dim_pi (k.glint s Z)

theorem gap_sum (Z U) :
    (k.scan s Z).delta (k.read s U) =
      Scale.sum fun i => (k.glint s Z i).delta (k.pixel s U i) := by
  have e : (k.scan s Z).leak (k.read s U) = Scale.sum fun i =>
      (k.glint s Z i).leak (k.pixel s U i) := by
    rw [k.scan_glint]; exact Sub.leak_pi (k.glint s Z) (k.pixel s U)
  have e' : (k.read s U).leak (k.scan s Z) = Scale.sum fun i =>
      (k.pixel s U i).leak (k.glint s Z i) := by
    rw [k.scan_glint]; exact Sub.leak_pi (k.pixel s U) (k.glint s Z)
  rw [Sub.delta, e,e']
  focus_sum
  intro; rfl

end Sail
end OAI.NumberTheory.RankCircuits.SQ.Setup
