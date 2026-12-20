/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.SourceVer

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees

/-- Clean cut results. -/
class Tight : Prop where
  loss_nonneg {z : Station} {k : Setup z} {Z} (h : k.Fixed Z)
      {b : ℝˢ} (lo : 0 ≤ b) (hi : b ≤ 2*k.W.v) :
    0 ≤ₐ[k.W.v] k.loss b Z
  loss_le {z : Station} {k : Setup z} {Z} (h : k.Fixed Z)
      {b : ℝˢ} (lo : 0 ≤ b) (hi : b ≤ k.W.v) :
    k.loss b Z ≤ₐ[k.W.v] 2 * (k.debt Z).val
  source_upper {z : Station} {k : Setup z} {C Z} (h : k.Regular C Z)
      {b : ℝˢ} (lo : 0 ≤ b) (hi : b ≤ 2*k.W.v) (U) :
    (z.sec b).d U ≤ₐ[k.W.v]
      b * (k.globalSec.d Z).val / k.len + C * ((k.loss b Z).val + (k.source b Z).delta U)
  source_lower {z : Station} {k : Setup z} {C Z} (h : k.Regular C Z)
      {b : ℝˢ} (lo : 0 ≤ b) (hi : b ≤ 2*k.W.v) :
    b * (k.globalSec.d Z).val / k.len - C * (k.loss b Z).val
      ≤ₐ[k.W.v] (z.sec b).d (k.source b Z)

  spec_enter {z : Station} (k : Setup z) {s : Slot} (hs : s.Good k.f)
      {p} (hp : z.Has p) :
    (z.sec k.W.v).Spec (k.skin s) p (k.enter s) (k.enterY s p)
  loose {z : Station} {k : Setup z} {s : Slot} (hs : s.Good k.f)
      {C Z} (h : k.Clean C Z) :
    k.Depicts s Z (k.loose s Z)
  loose_rebate {z : Station} {k : Setup z} {s : Slot} (hs : s.Good k.f)
      {C Z} (h : k.Clean C Z) :
    - ((k.body s 0).d (k.loose s Z)).val +
      (Scale.sumOn k.roof.pays
        ((z.sec k.W.v).refund (k.skin s) (k.enter s) (k.source k.W.v Z) ⊥)).val
    ≤ₐ[k.f.v] (C + s.nu) * ((k.debt Z).val + s.mu) + C * (k.debt Z).val

namespace Setup

variable {z : Station} {k : Setup z} {s : Slot}
    {Z : k.space.Sub} {U : (z.X s).Sub} {C : ℝˢ}

variable [Tight]

theorem debt_nonneg (h : k.Fixed Z) :
    0 ≤ₐ[k.W.v] k.debt Z :=
  Tight.loss_nonneg h (by trop) (by trop)

variable [Soundness]

/-- Shorter source cuts also land in the portrait, even
without the expansion twist. -/
theorem Depicts.ev_source (hs : s.Good k.f) (h : k.Depicts s Z U)
    (clean : k.Clean C Z) {b : ℝˢ} (lo : 0 ≤ b) (hi : b ≤ k.W.v) :
    (z.ev s b).image (k.source b Z) ⊆ₐ[k.f] U := by
  have t := Tight.loose hs clean
  have live : z.Live s := by xtrop only [hs]
  let e : ℤˢ := k.offset
  have stable : (z.ver s (z.powMat k.p₀ e)).image (k.loose s Z) ⊆ₐ[k.f] k.loose s Z :=
    t.paid.invariant hs (show k.W.Mod (z.price (z.powMat k.p₀ e)) by xtrop +zetaDelta only [])
  refine (LeAt.of_le ?_).trans (stable.trans (t.unique hs h).1)
  rw [loose,enter, ← Hom.image_comp, ← Hom.comp_assoc,
    (z.turn_inverse live (by xtrop +zetaDelta only [])).1, Hom.id_comp]
  have wb : z.Width b := by xtrop only [lo,hi]
  have p := z.ev_vx live (wb.pass k.exp_width (by trop -triggers only [hi]))
  rw [z.ver_one live,Hom.id_comp] at p
  rw [← p,Hom.image_comp]
  exact Hom.image_mono _ (Hom.image_le.mpr (k.source_one wb k.exp_width hi Z).ge)

end Setup

end OAI.NumberTheory.RankCircuits.SQ
