module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourRide
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic

/-!
# Slides by calibrated rides

This gives the moves (Tiny and Affine) of grid seats over the
alignment chords, and the slide for each pair of linked rides.
The numerical requirements on gear will be met by asymptotics.

-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open Fr Digit Real Filter

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

def World.topDur (W : World) (a : Slice) := a.amp * a.m.long W.H
def World.botDur (W : World) (a : Slice) := a.amp * a.m.short W.H

structure Cal (p : Nat.Primes) (ι : Type) [Fintype ι]
    (W : World) (a : Slice) (g : Gear) : Prop where
  ok : W.Ok
  room : Grid.Room (W.topDur a) (W.botDur a) g.h
  long : W.botDur a < W.topDur a
  tail : 0 ≤ g.l
  coarse : W.K ≤ a.m.coarse
  thickness : W.K * (p.val:ℝ) ^ g.k ≤ a.m.coarse
  width : Clasp.pad p ι g.k * g.h ≤ a.m.offsets W.H
  speed : Clasp.pad p ι g.k * W.topDur a ≤ a.m.M ^ 60 * W.H
  short : g.l ≤ W.topDur a * (a.m.M ^ 700)⁻¹
  cap : Fintype.card ι * (g.h + g.k * g.l) * logP p ≤ W.C * W.H * exp (-a.shift)
  noise : g.k * (Fintype.card ι * g.l) * logP p ≤ exp (-a.shift) * (W.err * W.H) / 2

namespace Ride

open Pass Grid

variable (W : World) (a : Slice) (g : Gear)

def seat (r : Ride p ι) (n : ℕ) (d : Pitch p ι := live) : Seat p ι n :=
  Clasp.warm r.clasps cell (Grid.top p ι n) (Grid.bot p ι n) (W.topDur a) (W.botDur a) d

lemma seat_moment (r : Ride p ι) (n d) : (r.seat W a n d).moment = r.moment d :=
  r.clasp_moment d

structure SetUp (z : Traj p ι) (r : Ride p ι) (n : ℕ) : Prop where
  cal : Cal p ι W a g
  sane : z.Sane
  bounded : z.Bounded W.K
  valid : r.Valid z g
  margin : Margin n z.Λ (W.topDur a) a.m.coarse (lo r.clasps) (hi r.clasps)

variable {W a g} {r s : Ride p ι} {n : ℕ} {z : Traj p ι}

lemma Recast.seat (h : r.Recast s) (W a n) : s.seat W a n = r.seat W a n :=
  Warm.ext (h.shell n _) (h.shell n _) (by rw [seat_moment, seat_moment, h.moment])

lemma Valid.setUp (hv : r.Valid z g) (hc : Cal p ι W a g) (hz : z.Sane) (hb : z.Bounded W.K) :
    ∀ᶠ n in atTop, SetUp W a g z r n := by
  have ht := hc.room.bot_nonneg.trans_lt hc.long
  exact (hv.spine.margin hb ht hc.thickness).mono fun n hm => ⟨hc, hz, hb, hv, hm⟩

variable [ClaspAPI p.val]

namespace SetUp

variable (h : SetUp W a g z r n)
include h

lemma exactness : Clasp.Exact r.clasps cell (Grid.top p ι n) (Grid.bot p ι n)
    (W.topDur a) (W.botDur a) g.h g.k :=
  h.valid.spine.exactness h.cal.room h.margin

lemma good {d} (hp : r.Plays d) : Good W a r.base z (r.seat W a n d) where
  sane := h.sane
  bounded := h.bounded.mono h.cal.coarse
  holds := (h.valid.spine.holds h.cal.room h.margin h.sane
    (hp.spaced h.valid)).mono h.cal.width
  deviation := by
    rw [seat_moment]
    exact (hp.deviation h.valid h.cal.room.nonneg h.cal.tail).trans h.cal.cap

variable {t : ℝ}

lemma tiny {d} (hp : r.Plays d) (ht : 0 ≤ t)
    (hj : ∀ u ∈ slit p, ∀ c ∈ (r.clasps u).hot ++ (r.clasps u).cold, ∀ i,
      |live c i - d c i| ≤ t * g.l) :
    Tiny W a t (r.seat W a n) (r.seat W a n d) := by
  have e : 0 ≤ (a.m.M ^ 700)⁻¹ * t := by positivity
  refine Warm.Tiny.mono (h.exactness.tiny
    (h.valid.live.spaced h.valid) (hp.spaced h.valid) e ?_) ?_ e h.cal.speed le_rfl
  · intro u hu c hc i _
    apply (hj u hu c hc i).trans
    rw [mul_comm t, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h.cal.short ht
  · have := logP_pos p
    have := h.cal.room.bot_nonneg.trans h.cal.long.le
    unfold Clasp.pad
    positivity

lemma jump (hm : r.Marked g t) (ht : 0 ≤ t) :
    Tiny W a t (r.seat W a n) (r.seat W a n (chord t 0)) :=
  h.tiny (hm.play h.valid ht ⟨by norm_num, by norm_num⟩) ht
    fun _ hu _ hc => hm.jump h.valid (mul_nonneg ht h.cal.tail) hu hc

lemma tiny_self (ht : 0 ≤ t) : Tiny W a t (r.seat W a n) (r.seat W a n) :=
  h.tiny h.valid.live ht fun _ _ _ _ _ => by simpa using mul_nonneg ht h.cal.tail

lemma aff (hm : r.Marked g t) (ht : 0 ≤ t) :
    Aff (fun v => r.seat W a n (chord t v)) :=
  h.exactness.affine (d := start) (v := speed t)
    fun _ hv => (hm.play h.valid ht hv).spaced h.valid

end SetUp

omit [ClaspAPI p.val] in
private lemma warm_ext {D : Type} [AddCommGroup D] {x y : Warm p D} {rate G T B z}
    (hx : x.Ready rate G T B z) (hy : y.Ready rate G T B z) (hlt : B < T)
    (u : x.upper = y.upper) (l : x.lower = y.lower) : x = y := by
  refine Warm.ext u l ?_
  have eq := hx.norm_diff
  rw [u, l, hy.norm_diff, add_right_inj] at eq
  exact mul_left_cancel₀ (by norm_num) (mul_right_cancel₀ (sub_ne_zero.mpr hlt.ne') eq.symm)

variable {t : ℝ}

lemma Joint.zig (j : Joint g t r s) (hr : SetUp W a g z r n) (hs : SetUp W a g z s n)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (e : r.base = s.base) :
    Zig (Good W a r.base z) (Tiny W a t) Aff t (r.seat W a n) (s.seat W a n) := by
  have gs := hs.good hs.valid.live
  rw [← e] at gs
  have L (v) hv := hr.good (j.left.play hr.valid ht.1 (s := v) hv)
  have R (v) hv := hs.good (j.right.play hs.valid ht.1 (s := v) hv)
  rw [← e] at R
  refine ⟨hr.good hr.valid.live, gs, _, _, _, gs, L, R,
    hr.jump j.left ht.1, hs.jump j.right ht.1, hs.tiny_self ht.1,
    hr.aff j.left ht.1, hs.aff j.right ht.1, ?_⟩
  have ht' : t ∈ Set.Icc (-1:ℝ) 2 :=
    ⟨le_trans (by norm_num) ht.1, ht.2.trans (by norm_num)⟩
  have room := hr.cal.room
  exact warm_ext (L t ht').holds.ready (R t ht').holds.ready hr.cal.long
    (j.shell hr.valid hs.valid ht n (room.bot_nonneg.trans room.range) (room.small.trans room.range))
    (j.shell hr.valid hs.valid ht n room.bot_nonneg room.small)

lemma Link.zig (h : Link g t r s)
    (hc : Cal p ι W a g) (hz : z.Sane) (hb : z.Bounded W.K)
    (hr : r.Valid z g) (hs : s.Valid z g) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∀ᶠ n in atTop, Zig (Good W a r.base z) (Tiny W a t) Aff t (r.seat W a n) (s.seat W a n) := by
  obtain ⟨r', s', e, f, j, hr', hs'⟩ := h.mark hr hs
  filter_upwards [hr'.setUp hc hz hb, hs'.setUp hc hz hb] with n x y
  rw [← e.base, ← e.seat, ← f.seat]
  exact j.zig x y ht (by rw [e.base, f.base, h.base_eq])

lemma Link.slide {b price} (h : Link g (W.t b) r s)
    (hc : Cal p ι W a g) (hz : z.Sane) (hb : z.Bounded W.K)
    (hr : r.Valid z g) (hs : s.Valid z g) (ht : b ∈ Set.Icc 0 W.P)
    (hp : |s.score - r.score - price| ≤ exp (-a.shift) * (W.err * b) / 2) :
    ∀ᶠ n in atTop, Slide W a r.base z b price (r.seat W a n) (s.seat W a n) := by
  have ht' := hc.ok.t_mem ht
  filter_upwards [h.zig hc hz hb hr hs ht'] with n hn
  refine ⟨hn, ?_⟩
  rw [seat_moment, seat_moment]
  suffices g.k * (Fintype.card ι * (W.t b * g.l)) * logP p ≤ exp (-a.shift) * (W.err * b) / 2 by
    apply (abs_sub_le _ (s.score - r.score) _).trans
    exact (add_le_add ((h.fare hr hs (mul_nonneg ht'.1 hc.tail)).trans this) hp).trans (add_halves _).le
  have := hc.ok.err
  calc
    _ = g.k * (Fintype.card ι * g.l) * logP p * W.t b := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc.noise ht'.1
    _ = exp (-a.shift) * (W.err * (W.H * W.t b)) / 2 := by ring
    _ ≤ _ := by gcongr; exact hc.ok.mul_t_le ht

lemma Plain.good (hp : r.Plain) (hc : Cal p ι W a g) (hz : z.Sane) (hb : z.Bounded W.K)
    (hr : r.Valid z g) :
    ∀ᶠ n in atTop, Good W a r.base z (r.seat W a n) ∧ (r.seat W a n).moment = r.base := by
  filter_upwards [hr.setUp hc hz hb] with n hn
  exact ⟨hn.good hr.live, by rw [seat_moment, hp.moment]⟩

end Ride

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
