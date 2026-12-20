/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Book.Quote
public import OAI.NumberTheory.RankCircuits.Pool.Flags
public import OAI.NumberTheory.RankCircuits.Lens.HighLens
public import OAI.NumberTheory.RankCircuits.Lens.PaintVL

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes

variable {z : Station} {k : Setup z} {s : Slot}
variable {p : HPrime}

abbrev JointObj (z : Station) (s : Slot) (p : HPrime) := z.Y s p .canon

/-- Hot entry assuming canonical mode. -/
def ignite (k : Setup z) (s : Slot) (p : HPrime) :
    z.Vy k.W.v p ⟶ₕ JointObj z s p :=
  (z.verY s p .canon .canon (z.powMat k.p₀ (-(k.offset : ℤˢ)))).comp
    (z.ey s p k.W.v)

@[legal] theorem legal_ignite (k : Setup z) : Legal k.ignite := by
  unfold ignite
  legal

/-- Prime conditions here, plus a bound on its log for convenience. -/
structure Lit (k : Setup z) (p : HPrime) : Prop where
  has : z.Has p
  canon : k.coat p = .canon
  away : p ≠ k.p₀
  bounded : k.g.Mod p.log

abbrev paint (z : Station) (s : Slot) (p : HPrime) := z.paint s p .canon

def flame (k : Setup z) (s : Slot) (p : HPrime) (B : (z.V k.W.v).Sub) :=
  (k.ignite s p).image ((z.sec k.W.v).red p B)

def hearth (k : Setup z) (s : Slot) (p : HPrime) (B : (z.V k.W.v).Sub) (X : (z.X s).Sub) :=
  k.flame s p B ⊔ paint z s p X

@[legal] theorem legal_paint (z : Station) : Legal (paint z) := by unfold paint; legal
@[legal] theorem legal_flame (k : Setup z) : Legal k.flame := by unfold flame; legal
@[legal] theorem legal_hearth (k : Setup z) : Legal k.hearth := by unfold hearth; legal

namespace Lit

variable (l : k.Lit p)
include l

theorem model (live : z.Live s) :
    RadialModel z.B (paint z s p) s (z.rad s) (z.radY s p .canon) :=
  z.radialModel live l.has z.valid_canon

theorem red (live : z.Live s) : (k.skin s).red p = z.paint s p (k.coat p) :=
  z.slot_red live l.has _ (l.canon.symm ▸ z.valid_canon)

theorem flame_le (sok : s.Good k.f) (B) :
    k.flame s p B ≤ paint z s p ((k.enter s).image B) := by
  have e := (k.enter_spec sok l.has).red_image B
  rw [l.red (by xtrop only [sok])] at e
  unfold enterY at e
  rw [l.canon] at e
  exact e

theorem refund (sok : s.Good k.f) (B X) :
    (z.sec k.W.v).refund (k.skin s) (k.enter s) B X p =
    (paint z s p ((k.enter s).pass B X)).leak (k.hearth s p B X) := by
  rw [(k.enter_spec sok l.has).refund_eq, l.red (by xtrop only [sok])]
  unfold enterY
  rw [l.canon]
  rfl

end Lit

/-- The star side read from a slot, with a radial interval to charge. -/
structure Socket (k : Setup z) (p : HPrime) (s : Slot) (X : z.H.Obj) where
  l : ℝˢ
  r : ℝˢ
  span : l ≤ r
  depth : z.G.R
  view : CutMap (z.X s) X
  tap : JointObj z s p ⟶ₕ X
  read (U) : view U = tap.image (paint z s p U)
  slice : tap.comp ((z.radY s p .canon).slice l r) = tap
  roll : (JointObj z s p).rollIm depth ≤ tap.ker
  bounds : 0 ≤ depth ∧ k.g.Mod depth
  lit : k.Lit p
  good : s.Good k.g

/-- Capture available as a function of radial position. -/
def piece (z : Station) (s : Slot) (p : HPrime)
    (M : (JointObj z s p).Sub) (U : (z.X s).Sub) (x : ℝˢ) :=
  (paint z s p (U ⊓ (z.rad s x).range)).leak M

@[legal] theorem legal_piece (z : Station) : Legal (piece z) := by unfold piece; legal

namespace Lit
variable (l : k.Lit p)
include l

theorem nested (live : z.Live s) {x y} (h : x ≤ y) :
    (z.rad s x).range ≤ (z.rad s y).range := by
  have e : (z.rad s y).comp (z.rad s x) = z.rad s x := by
    rw [(l.model live).cold.comp, min_eq_right h]
  rw [← e, Hom.range, Hom.image_comp]
  exact Hom.image_le_range ..

theorem piece_mono (live : z.Live s) (M U) : Monotone (piece z s p M U) :=
  fun _ _ h => Sub.leak_mono_left
    ((l.model live).mono (inf_le_inf_left _ (l.nested live h))) _

theorem piece_bounds (live : z.Live s) (M U x) :
    0 ≤ piece z s p M U x ∧ piece z s p M U x ≤ (paint z s p U).leak M :=
  ⟨Sub.leak_nonneg ..,Sub.leak_mono_left ((l.model live).mono inf_le_left) _⟩

end Lit

namespace Socket

variable {X : z.H.Obj} (a : k.Socket p s X)

include a

theorem live : z.Live s := by xtrop only [a.good]
theorem ok : s.Good k.f := by xtrop only [a.good]
theorem model :
    RadialModel z.B (paint z s p) s (z.rad s) (z.radY s p .canon) :=
  a.lit.model a.live

theorem lip (U V) : (a.view U).leak (a.view V) ≤ a.depth * U.leak V := by
  rw [a.read,a.read]
  exact a.model.leak_image a.roll a.bounds.1 _ _

theorem mod_dim : k.g.Mod X.dim := by
  have h := a.lip ⊤ ⊥
  rw [CutMap.top,CutMap.bot,Sub.leak_bot,Sub.leak_bot,Sub.dim_top,Sub.dim_top,
    z.dim_X a.live] at h
  xrtrop only [X.dim_nonneg,h,a.bounds,a.good]

theorem send {U V} (h : U ⊆ₐ[k.g] V) : a.view U ⊆ₐ[k.g] a.view V := by
  rw [a.read,a.read]
  exact a.model.image_mono a.roll a.bounds.2 h

theorem left (U) : paint z s p (U ⊓ (z.rad s a.l).range) ≤ a.tap.ker := by
  refine (a.model.cut_support inf_le_right).trans ?_
  rw [← a.slice, Hom.ker, ← Hom.image_le, Hom.range, ← Hom.image_comp,
    Hom.comp_assoc, ← a.model.hot.comm_slice,
    a.model.hot.prefix_before le_rfl a.span]
  apply Hom.image_le_iff.mpr
  intro x _
  simp

theorem right {U} (split : (z.rad s).Split k.g U) :
    a.view U ⊆ₐ[k.g] a.view (U ⊓ (z.rad s a.r).range) := by
  have r : a.tap.comp (z.radY s p .canon a.r) = a.tap := by
    rw [← a.slice, Hom.comp_assoc, ← a.model.hot.comm_slice,
      a.model.hot.prefix_after a.span le_rfl]
  have inc : a.view U ≤ a.view ((z.rad s a.r).image U) := by
    rw [a.read, ← r, Hom.image_comp, a.read]
    exact Hom.image_mono _ (a.model.cut ..)
  refine (LeAt.of_le inc).trans (a.send ?_)
  exact Sub.leAt_iff.mpr fun _ hx => Sub.mem_inf.mpr
    ⟨Sub.leAt_iff.mp (split a.r) hx,
      Sub.leAt_iff.mp (LeAt.of_le (Hom.image_le_range ..)) hx⟩

theorem take {U} (split : (z.rad s).Split k.g U) (M) :
    (a.view U).leak (a.tap.image M) ≤ₐ[k.g.v]
      (piece z s p M U a.r - piece z s p M U a.l).val := by
  let Vr := U ⊓ (z.rad s a.r).range
  let Vl := U ⊓ (z.rad s a.l).range
  let H := paint z s p
  have main : (a.view Vr).leak (a.tap.image M) ≤ (H Vr).leak M - (H Vl).leak M := by
    have le : H Vl ≤ H Vr :=
      a.model.mono (inf_le_inf_left _ (a.lit.nested a.live a.span))
    rw [a.read, Hom.leak_image, Hom.preimage_image]
    apply (Sub.leak_anti_right _ (sup_le_sup_right (a.left U) M)).trans
    have e := Sub.sup_leak (H Vr) (H Vl) M
    rw [sup_eq_left.mpr le] at e
    exact le_sub_iff_add_le.mpr (le_of_eq e.symm)
  have approx : (a.view U).leak (a.tap.image M) ≤ₐ[k.g.v]
      ((a.view Vr).leak (a.tap.image M)).val := by
    have t : k.g.Tiny ((a.view U).leak (a.view Vr)) := (a.right split).tiny
    xrtrop only [t,
      Sub.leak_triangle (a.view U) (a.view Vr) (a.tap.image M)]
  exact approx.trans (show ((a.view Vr).leak (a.tap.image M)) ≤ₐ[k.g.v]
    ((H Vr).leak M - (H Vl).leak M).val by xrtrop only [main])

variable {t : Slot} (b : k.Socket p t X)

def feed := a.tap.comp (k.ignite s p)

/-- One-layer capture. A charge at socket a whose denominator includes hot
entry of B into slot s is compared to a star reading W from slot t that
also covers B. This works for synchronized sockets (same hot feed). C is
the desired subspace in s, F the floor, U is what was actually available. -/
theorem capture
    (sync : a.feed = b.feed)
    (B : (z.V k.W.v).Sub) (U F C : (z.X s).Sub) (W : (z.X t).Sub)
    (split : (z.rad s).Split k.g U)
    (copy : C ⊆ₐ[k.g] U)
    (cover : (k.enter t).image B ⊆ₐ[k.g] W) :
    ((a.view C).leak (b.view W) - (a.view F).leak (b.view W)).val ≤ₐ[k.g.v]
      (piece z s p (k.hearth s p B F) U a.r -
       piece z s p (k.hearth s p B F) U a.l).val := by
  let S := a.tap.image (k.flame s p B)
  have land : S ⊆ₐ[k.g] b.view W := by
    refine LeAt.trans ?_ (b.send cover)
    apply LeAt.of_le
    rw [b.read]
    change a.tap.image ((k.ignite s p).image _) ≤ _
    rw [← Hom.image_comp, ← feed, sync, feed, Hom.image_comp]
    exact Hom.image_mono _ (b.lit.flame_le b.ok B)
  have bound :
      ((a.view C).leak (b.view W) - (a.view F).leak (b.view W)).val ≤ₐ[k.g.v]
      (a.view U).leak (a.tap.image (k.hearth s p B F)) := by
    rw [hearth,Hom.image_sup,← a.read]
    change _ ≤ₐ[k.g.v] (a.view U).leak (S ⊔ a.view F)
    xrtrop only [(a.send copy).tiny,land.tiny,
      (a.view C).leak_triangle (a.view U) (b.view W),
      (a.view U).leak_triangle (S ⊔ a.view F) (b.view W),
      S.sup_leak (a.view F) (b.view W),
      Sub.leak_anti_right S (show b.view W ≤ a.view F ⊔ b.view W from le_sup_right)]
  exact bound.trans (a.take split _)

end Socket

end OAI.NumberTheory.RankCircuits.SQ.Setup
