module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Marker
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowSides
public import OAI.NumberTheory.Langlands.Sb.SbPair
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimePlaces.PlacesValid
public import OAI.NumberTheory.Langlands.SatTensor

/-!
# Passive extension

Tensor a slot tape with an arbitrary positive rank neutral wire,
preserving validity, marker and lens laws, and cheapness.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open ArithmeticIntersections
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {U : Set Nat.Primes}
    {X : Type} [MeasurableSpace X] {σ : Measure X}
    {t : SlotTape R L X} {B C : Box L} {q : Probe L}
    {p : Nat.Primes} {j : ℤ} {r : ℝ}

open Arith Bundle


/-- Cylinder adding a passive wire to the right. -/
def up (A D : R.Bundle) : RankHom A.Cut (A.tensor D).Cut :=
  (Sb.pair A.gen D.gen).leftHom' ((Sb.rk_top D.gen).symm ▸ (len _).nonneg D.gen)

theorem up_scale (A D : R.Bundle) : (up A D).scale = D.rank := Sb.rk_top D.gen

theorem up_apply (A D : R.Bundle) (X : A.Cut) : up A D X = X.tensor ⊤ :=
  (Sb.tensor_top ..).symm

theorem up_push (A A' D : R.Bundle) (f : Mor A.gen A'.gen) (X : A.Cut) :
    (f ▷ₐ D.gen).push (up A D X) = up A' D (f.push X) := by
  rw [up_apply, up_apply, Sb.push_tensor, Mor.aid_push]

theorem rank_tensor (A D : R.Bundle) : (A.tensor D).rank = A.rank * D.rank := len_tObj A.gen D.gen

theorem Paid.rational {A : R.Bundle} {X : A.Cut} {f : ℝ} (h : Paid A X f) : A.Rational X :=
  d_ne_bot.mp fun hh => by simp [Paid, hh] at h

theorem Paid.tensor {A D : R.Bundle} {X : A.Cut} {Y : D.Cut} {f g : ℝ}
    (hx : Paid A X f) (hy : Paid D Y g) :
    Paid (A.tensor D) (X.tensor Y) (f * rk Y + g * rk X) := by
  let h := hx.rational
  let k := hy.rational
  unfold Paid at *
  rw [d_tensor h k, h.d_eq, k.d_eq, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
    ← EReal.coe_neg, EReal.coe_le_coe_iff, neg_add, ← neg_mul, ← neg_mul]
  rw [h.d_eq, ← EReal.coe_neg, EReal.coe_le_coe_iff] at hx
  rw [k.d_eq, ← EReal.coe_neg, EReal.coe_le_coe_iff] at hy
  exact add_le_add (mul_le_mul_of_nonneg_right hx ((len _).nonneg Y.obj))
    (mul_le_mul_of_nonneg_right hy ((len _).nonneg X.obj))

theorem Paid.up {A D : R.Bundle} {X : A.Cut} {f : ℝ}
    (hx : Paid A X f) (hd : D.Neutral) :
    Paid (A.tensor D) (up A D X) (D.rank * f) := by
  have ht : Paid D ⊤ 0 := by simp [Paid, d_top, hd.deg]
  rw [up_apply,mul_comm]
  simpa only [Sb.rk_top,zero_mul,add_zero] using! hx.tensor ht

/-- Right cylinder (passive wire). -/
def back (A D : R.Bundle) : RankHom D.Cut (A.tensor D).Cut :=
  (Sb.pair A.gen D.gen).rightHom' ((Sb.rk_top A.gen).symm ▸ (len _).nonneg A.gen)

theorem back_scale (A D : R.Bundle) : (back A D).scale = A.rank := Sb.rk_top _

theorem back_apply (A D : R.Bundle) (Y : D.Cut) : back A D Y = (⊤ : A.Cut).tensor Y :=
  (Sb.top_tensor ..).symm

theorem Paid.back {A D : R.Bundle} {Y : D.Cut} {f : ℝ}
    (hy : Paid D Y f) (ha : A.Neutral) :
    Paid (A.tensor D) (back A D Y) (A.rank * f) := by
  have ht : Paid A ⊤ 0 := by simp [Paid, d_top, ha.deg]
  rw [back_apply,mul_comm]
  simpa only [Sb.rk_top,zero_mul,zero_add] using! ht.tensor hy

theorem paid_iff {A : R.Bundle} {X : A.Cut} {f : ℝ} :
    Paid A X f ↔ (↑(-f) : EReal) ≤ A.d X := by
  rw [Paid, EReal.coe_neg, EReal.neg_le]

namespace SlotTape

@[instance_reducible] def passive (t : SlotTape R L X) (D : R.Bundle) : SlotTape R L X where
  base := t.base.tensor D
  width := t.width
  mult := D.rank * t.mult
  slot B := up t.base D (t.slot B)
  mark B := (t.mark B).push (up t.base D)


section
variable (t) (D : R.Bundle)

theorem base_passive : (t.passive D).base = t.base.tensor D := rfl

@[simp] theorem width_passive : (t.passive D).width = t.width := rfl

theorem mult_passive : (t.passive D).mult = D.rank * t.mult := rfl

theorem slot_passive (B) : (t.passive D).slot B = up t.base D (t.slot B) := rfl

theorem mark_passive (B) : (t.passive D).mark B = (t.mark B).push (up t.base D) := rfl

theorem cell_passive (B s) : ((t.passive D).mark B).cell s = up t.base D ((t.mark B).cell s) :=
  rfl

@[simp] theorem reads_passive :
    (t.passive D).Reads U p j B C r ↔ t.Reads U p j B C r :=
  ⟨fun h => ⟨h.toLens,h.mem,h.src,h.tgt⟩, fun h => ⟨h.toLens,h.mem,h.src,h.tgt⟩⟩

end

theorem Projects.passive {u : SlotTape R L X} {f : Mor t.base.gen u.base.gen}
    (h : t.Projects u f) (D : R.Bundle) :
    (t.passive D).Projects (u.passive D) (f ▷ₐ D.gen) where
  width_le := h.width_le
  mult_eq := congrArg (D.rank * ·) h.mult_eq
  integral := h.integral.tensor (integral_aid D)
  push hb := by rw [slot_passive, slot_passive, up_push, h.push hb]
  push_cell hb s := by rw [cell_passive, cell_passive, up_push, h.push_cell hb]


variable {D : R.Bundle}

theorem Offer.passive {s e f} (h : t.Offer B s e f) (hd : D.Neutral) :
    (t.passive D).Offer B s (D.rank * e) (D.rank * f) := by
  obtain ⟨V,hV,he,hf⟩ := h
  refine ⟨_, (up t.base D).monotone hV, ?_, hf.up hd⟩
  rw [cell_passive,RankHom.rdist_apply,up_scale]
  exact mul_le_mul_of_nonneg_left he ((len _).nonneg D.gen)

theorem Efficient.passive {s ε i} (h : t.Efficient σ q s (ε / D.rank) i)
    (hd : D.Neutral) (pd : 0 < D.rank) : (t.passive D).Efficient σ q s ε i := by
  have e := Offer.passive h hd
  unfold Efficient
  rw [base_passive,rank_tensor]
  rw [← mul_assoc, mul_div_cancel₀ _ pd.ne', ← mul_assoc, mul_add, mul_div_cancel₀ _ pd.ne',
    ← mul_assoc, mul_comm D.rank] at e
  exact e

theorem Cheap.passive (h : t.Cheap σ q) (hd : D.Neutral) (pd : 0 < D.rank) :
    (t.passive D).Cheap σ q where
  scalar hr hb ε he := by
    filter_upwards [h.scalar hr hb _ (div_pos he pd)] with n hn
    simpa only [mul_div_cancel₀ _ pd.ne'] using! hn.up hd
  left hr hb hs ε he := by
    filter_upwards [h.left hr hb hs _ (div_pos he pd)] with n hn
    simpa only [mul_div_cancel₀ _ pd.ne'] using hn.passive hd
  right hr hb hs ε he := by
    obtain ⟨M,hM⟩ := h.right hr hb hs _ (div_pos he pd)
    exact ⟨D.rank * M,hM.mono fun _ hn =>
      by simpa only [mul_assoc,mul_div_cancel₀ _ pd.ne'] using hn.passive hd⟩
  efficient hs ε he := (h.efficient hs _ (div_pos he pd)).mono fun _ hn => hn.passive hd pd

theorem UniformCheap.passive (h : t.UniformCheap σ q) (hd : D.Neutral) (pd : 0 < D.rank) :
    (t.passive D).UniformCheap σ q where
  scalar hr hb := by
    obtain ⟨M,hM⟩ := h.scalar hr hb
    exact ⟨D.rank * M, fun n => by rw [mul_assoc]; exact (hM n).up hd⟩
  marker hr hb hs ε he := by
    obtain ⟨M,hM⟩ := h.marker hr hb hs _ (div_pos he pd)
    exact ⟨D.rank * M, fun n =>
      by simpa only [mul_assoc,mul_div_cancel₀ _ pd.ne'] using (hM n).passive hd⟩
  efficient hs ε he := (h.efficient hs _ (div_pos he pd)).mono fun _ hk n => (hk n).passive hd pd

end SlotTape

section
variable (P) (p : Nat.Primes) (a b : ℝ) (A D : R.Bundle)

class WindowUp : Prop where
  hom : ∀ {R : Arith} (v : R.Place) (a b : ℝ) (A D : R.Bundle),
    ∃ f : RankHom (Sb (v.reduce a b A.obj)) (Sb (v.reduce a b (A.tensor D).obj)),
      (∀ x, f x = v.lft a b A D x) ∧ f.scale = D.rank
  up : ∀ {R : Arith} (P : PrimePlaces R) (p) [(P.spec p).Good] (a b : ℝ) (A D : R.Bundle) X,
    P.sp p a b (A.tensor D) (up A D X) = (P.place p).lft a b A D (P.sp p a b A X)

variable [WindowUp]

def upAt := (WindowUp.hom (P.place p) a b A D).choose

theorem upAt_apply (x) : upAt P p a b A D x = (P.place p).lft a b A D x :=
  (WindowUp.hom ..).choose_spec.1 x

theorem upAt_scale : (upAt P p a b A D).scale = D.rank := (WindowUp.hom ..).choose_spec.2

theorem up_sp [(P.spec p).Good] (X) :
    P.sp p a b (A.tensor D) (up A D X) = upAt P p a b A D (P.sp p a b A X) := by
  rw [upAt_apply]
  exact WindowUp.up ..

end
/- End temporary. -/

theorem SlotTape.sp_slot_passive [WindowUp] [(P.spec p).Good] (D : R.Bundle) :
    P.sp p 0 r (t.passive D).base ((t.passive D).slot B) =
      upAt P p 0 r t.base D (P.sp p 0 r t.base (t.slot B)) :=
  up_sp P p 0 r t.base D _

namespace SlotTape.Valid

variable [WindowUp]
variable (v : t.Valid P U σ) (pv : P.ValidOn U) (D : R.Bundle)
include v pv

private theorem compatible (hp : p ∈ U) (hb : B.mass < t.width) (hr : 0 < r) (s : Set X) :
    ((t.markAt P p r B).push (upAt P p 0 r t.base D)).cell s =
      P.sp p 0 r (t.base.tensor D) (((t.passive D).mark B).cell s) := by
  have := pv.spec hp
  rw [cell_passive, up_sp, PMeter.cell_push, markAt, (v.specializes hp hb hr).cell]

theorem markAt_passive (hp : p ∈ U) (hb : B.mass < t.width) (hr : 0 < r) :
    (t.passive D).markAt P p r B = (t.markAt P p r B).push (upAt P p 0 r t.base D) :=
  PMeter.image_unique (compatible v pv D hp hb hr)

theorem lensPair_passive (h : t.Reads U p j B C r) :
    (t.passive D).lensPair P p r B C = (t.lensPair P p r B C).push (upAt P p 0 r t.base D) := by
  rw [lensPair, v.markAt_passive pv D h.mem h.src h.pos,
    v.markAt_passive pv D h.mem h.tgt h.pos]
  exact ((v.fits h).push_pair ..).symm

variable {D}

theorem law_lensPair_passive (pd : 0 < D.rank) (h : t.Reads U p j B C r) :
    ((t.passive D).lensPair P p r B C).law = (t.lensPair P p r B C).law := by
  rw [v.lensPair_passive pv _ h]
  exact PMeter.law_push _ _ (by rwa [upAt_scale])

theorem passive [R.NeutralTensor] (hd : D.Neutral) (pd : 0 < D.rank) :
    (t.passive D).Valid P U σ where
  bw := v.bw
  neutral := v.neutral.tensor hd
  width_pos := v.width_pos
  mult_pos := mul_pos pd v.mult_pos
  rank := by rw [base_passive, rank_tensor, mult_passive, width_passive, v.rank]; ring
  mono h hb := (up _ _).monotone (v.mono h hb)
  slot_rank {B} hb := by
    have e : rk (t.slot B) = _ := v.slot_rank hb
    rw [slot_passive, mult_passive]
    change rk (up t.base D (t.slot B)) = _
    rw [RankHom.rk_apply, up_scale,e,mul_assoc]
  indep h := by
    intro S hS x hx hn
    let f := up t.base D
    change Disjoint (f (t.slot x)) (S.sup (f.toBoundedLatticeHom ∘ t.slot))
    rw [← map_finset_sup, disjoint_iff, ← map_inf,
      disjoint_iff.mp (v.indep h hS hx hn), map_bot]
  lens hp hj hb hc hl := by
    have := pv.spec hp
    rw [sp_slot_passive,sp_slot_passive]
    exact (upAt ..).monotone (v.lens hp hj hb hc hl)
  short := v.short
  local_pair hp h ho hr := by
    have := pv.spec hp
    rw [sp_slot_passive,sp_slot_passive,disjoint_iff,← map_inf,
      disjoint_iff.mp (v.local_pair hp h ho hr),map_bot]
  prob := v.prob
  carrier hb := by rw [mark_passive,PMeter.carrier_push,v.carrier hb,slot_passive]
  law hb := by rw [mark_passive,PMeter.law_push, v.law hb]; rwa [up_scale]
  mark_mono h hb := PMeter.push_mono _ (v.mark_mono h hb)
  specializes hp hb hr := ⟨_, compatible v pv D hp hb hr⟩
  fits h := by
    rw [reads_passive] at h
    rw [v.markAt_passive pv D h.mem h.src h.pos, v.markAt_passive pv D h.mem h.tgt h.pos]
    exact (v.fits h).push _

end SlotTape.Valid
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
