module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.LensDial
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.LensLeg
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Knock
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Beacon

/-! # Hearing lens movements -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open DG _root_.CategoryTheory

open Emission PIT Probe Supply

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I J : Type} {S : Theme I} {T : Theme J}
variable {x : Years K S} {y : Years K T} {U : UFrame I} {V : UFrame J}
variable {F : Face} {m : S.Records} {n : T.Records}
variable {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ F}
variable {α : house x U F m ⟶ house y V F n} {H : Heart}
variable {π : U.Branch V}
variable {P : Projector (x.lot U F m) (y.lot V F n) π}

namespace LensLeg

variable (g : LensLeg P α) (l : LensDial P d s)
variable {u : P.Band} (z : l.Match u)

-- ABI for overrides in common coefficients.
-- Combined heart independent of layouts.

abbrev common (_g : LensLeg P α) :=
  Flash.combined π (y.lot V F n).H

abbrev left : AF (bill x U F m).reader.heart.C g.common.C :=
  g.plug.flash.left

abbrev right : AF (bill y V F n).reader.heart.C g.common.C :=
  Flash.right π (y.lot V F n).H

lemma left_ok : g.left.Scales 1 := g.plug.flash.left_scales
lemma right_ok : g.right.Scales 1 := Flash.right_scales ..

abbrev over :=
  (off x U F m l.src l.left).post g.left.inRoll
abbrev over' :=
  (off y V F n l.tgt l.right).post g.right.inRoll

/-- Raw override yoke. Its iso at core grain v and tick t is by
definition the bounded strip comparison on
`(stamp * seed v) * tick t` (ribbon stamps and reels). -/
abbrev yoke : g.wing.signal.Yoke ((g.over l).pre g.wing.left) (g.over' l) :=
  let m' := Ribbon.splice l.srcRig l.tgtRig z
  Blade.yoke _ (m'.yoke g.emits.admits g.plug l.fits) (0 : Idle)

/-- Left fit for the strip at a live core reading. -/
lemma ok (v : g.wing.core.Obj) (t) (h : (g.over l).live (g.wing.left.obj v) t) :
    (x.lot U F m).plan.ok
      ((x.viewer m).obj (l.srcRig.packet (g.wing.left.obj v, 0) t)) :=
  l.fits (g.wing.left.obj v, 0) _ h

/-- Unfolding equation. -/
lemma yoke_iso (v : g.wing.core.Obj) (t h k) :
    (g.yoke l z).iso v t h k =
    showIso ((((z.stamp.mul (u.seed v.val)).mul (Ribbon.tick z t)).place g.plug).total
      (g.ok l v t h)) := rfl

abbrev LeftKnock := Knock x U F m l.src l.left g.common g.left
abbrev RightKnock := Knock y V F n l.tgt l.right g.common g.right

variable (k : g.LeftKnock l) (k' : g.RightKnock l)
variable (ok : ∀ v, k.reel.ok (g.wing.left.obj v)) (ok' : ∀ v, k'.reel.ok (g.wing.right v))

/-- Contact at permanent stamps. Its iso is literally the left
reel iso (knock), strip iso, inverse right reel iso. -/
abbrev contact : Contact k.pole.log k'.pole.log :=
  ringContact _ k.reel k'.reel ok ok' (g.yoke l z)

lemma contact_iso (v : g.wing.core.Obj) (t h j) :
    (g.contact l z k k' ok ok').iso v t h j =
    k.reel.iso (ok v) h ≪≫
      (g.yoke l z).iso v t (k.reel.live (ok v) h) (k'.reel.live (ok' v) j) ≪≫
      (k'.reel.iso (ok' v) j).symm := rfl

theorem audible [PricingAPI] [PrismLaw]
    (e : Sunny s) (hx : Powered x U F m) (hy : Powered y V F n) :
    Audible α (g.contact l z k k' ok ok') :=
  g.crosses.ring e hx hy k.lit k'.lit g.reach (g.yoke l z) _ _ ok ok'

end LensLeg

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
