module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mint.ResealPlay
public import OAI.NumberTheory.Langlands.Glow
public import OAI.NumberTheory.Langlands.Calibration.LitInteger
import OAI.NumberTheory.Langlands.Gleam

/-! # The resealed mint glows -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Mint

open _root_.CategoryTheory DG
open scoped Ac

variable {N : Ac.{0}} [Tensor N] [Abel N] [Measured N] {H : Heart}
    [SealLaw]
    {Y : Mint H} {s : ActionA H.C N} {p : Performance Y.metal.C N}
    (b : Y.Boost s (Langlands.len N) p)
    {t : Play Y.remelt.C N} (inner : ∀ a, Y.coinage.Inner .full (t.obj a))

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

namespace Good

variable (y : Y.Good 1) (r : s.ModData t.action y.reborn.rise)
include inner y r

lemma glide (c : t.Coherent) (_b : Y.Boost s (Langlands.len N) p) :
    t.action.Slide p.action (acFunctor Y.emit.h) := by
  let v := t.performance c.sound
  have e : v.action = t.action := t.orch_action _
  have h : (Y.car s).Rides Y.openHeart.trace v.action := by
    rw [e]
    exact ride r
  rw [← e]
  exact y.acoustic.move y.clear v p inner (granted _b) (y.ready.see .full).runs
    (h.tune (y.rides _b)).some

lemma wave {m : Mist} (w : m.Wavering s) :
    m.Cloudy t.obj := by
  intro a b h
  let F k := (OverAF.basic (t.obj k)).seq (m.fogOver _)
  have e k : (F k).enh = (m.melt _).comp (t.obj k) := rfl
  have mem k : Y.coinage.Haze m .full (F k).enh :=
    ⟨_,inner k,e k⟩
  obtain ⟨u,g⟩ := w a b h
  let i := y.reborn.rise
  let z : AI (((s.right a).seq i).seq (m.fog _)) (((s.right b).seq i).seq (m.fog _)) :=
    m.mixAI (fun x j => i.iso (u x j)) (fun f => (g f).mono fun _ q =>
      (i.map_seq _ _).symm.trans ((congrArg i.map q).trans (i.map_seq _ _)))
  let k d := (Mist.backIso i t s r d).post (m.fog _)
  exact (y.record (y.acoustic.through m)).iso (mem a) (mem b)
    ((k a).trans (z.trans (k b).symm))

end Good

namespace Tails

variable (y : Y.Tails)
include y

lemma emitted : Y.remelt.price.Zeroth ((acFunctor Y.emit.h).seq Y.H0) where
  integral := y.toGood.melt.integral
  exact g := y.zeroth.exact (y.toGood.display.exact g)
  length X := (y.zeroth.length _).trans
    ((Y.metal.price.mass_iso (y.toGood.display.piece _ _ X).some).trans (y.toGood.display.mass _))

include b
open Calibration
variable [TensorMeasured N] [AllLengths N] [LocalAPI N] [Law.Calc]

lemma glows (hs : s.Coherent) {m : Mist} (w : m.Wavering s)
    (h : s.IsRealizable) : ∃ t, y.toGood.reborn.Glows s t := by
  obtain ⟨t,c,⟨r⟩,i⟩ := y.toGood.rising b hs
  have v := y.toGood.glide i r c b
  have k := y.toGood.wave i r w
  refine ⟨t,y.toGood.mint,c,⟨r⟩,fun a => (b.factor a).pull y.toGood.display
    (fun X => (v.some.app X a).untri), ⟨m,k⟩, ?_⟩
  obtain ⟨u⟩ := b.H0 y
  exact lit_integer (m.regular_play t k) y.emitted (v.trans ⟨⟨u.move,u.natural⟩⟩) h

end Tails
end OAI.NumberTheory.Langlands.LatticeModifications.Mint
