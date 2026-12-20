/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.EllipticRank.Down.Thin
public import OAI.NumberTheory.EllipticRank.Down.Guard

public import OAI.NumberTheory.RankCircuits.Torque.Probe.Slope
public import OAI.NumberTheory.RankCircuits.Torque.Probe.MaskVia
public import OAI.NumberTheory.RankCircuits.Torque.Probe.Shelter
public import OAI.NumberTheory.RankCircuits.Torque.Probe.Transmit

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Prism

open NSA Growth ScaleSeq Igneous Igneous.Freeze
open Square HX Pas Assembly
set_option synthInstance.maxSize 4096


namespace Rotor

open HX.Obj

variable {z : Archive} {s : Slot} {p : HPrime}

variable [Keeps z]

lemma Valid.veil (hs : z.main.Live s) (hp : z.main.Has p)
    (T : Torch z) (e : Shelters T p) {m : ℕˢ} {D : Rotor z.Spect m}
    (h : D.Valid s.t) (w : D.Sized)
    (mA : z.main.G.Mod D.a) (x) :
    let b := z.hawser.hot s p .sep
    let C := b.stripe D.dye + (z.main.rampY s p .sep).scale D.a mA
    let g := T.hot s p .sep (T.pivot (-D.k))
    (g.image ((b.seat D.encode).image (C.cut x))).leak (z.main.prismY s p) ≤
      ((b.seat D.encode).image (C.cut (x-haze))).leak (z.main.prismY s p) := by
  intro b C g
  have stripe : b.Striped D.dye _ :=
    (z.hawser.hot_covers hs hp (by trop)).stripe (h.paint_printable (by trop) _)
  have lines (u) : ∃ l : Shield.Line z.Spect, ∀ i, l i = tooth z s ((u-D.dye i) / D.a) := by
    have h : Legal (fun i => tooth z s ((u-D.dye i) / D.a)) := by
      unfold tooth Stairs.point; legal
    obtain ⟨l,e⟩ := h.internal
    exact ⟨l,congrFun e.symm⟩
  obtain ⟨lo,l⟩ := lines (x-haze)
  obtain ⟨hi,r⟩ := lines x
  apply h.guard hs hp w T e (lo:=lo) (hi:=hi)
  constructor
  · simp only [l,r]; exact h.tooth_slope s x
  · simp only [l]; intro; exact tooth_le ..
  · intro c a k
    exact highButton hs hp h.a_pos mA stripe x c a (by simpa only [r] using k)
  · intro c a k
    exact ⟨_,thin_low hs hp a,thin_free hs hp a,
      lowButton hs hp h.a_pos mA stripe _ c a (by simpa only [l] using k)⟩
