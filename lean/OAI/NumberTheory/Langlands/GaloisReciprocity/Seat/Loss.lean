module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Frames
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.RadixOps
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide
import Mathlib.Tactic.LinearCombination

/-!
# Relative window loss

A width shift need not transport specialized apertures isomorphically.
Here `loss` measures kernel length, allowing also a quotient by a smaller
specialization (relative case).

Tools for composition, concatenation, and shifting a step across
an auxiliary shuttle.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

open Combinatorics.Langlands

open ArithmeticIntersections

section
variable {B D : Type} [Lattice B] [Ranked B] [Lattice D] [Ranked D]

private theorem subgap {f : B → D} {g : D → B} (gf : GapConnection f g)
    {i b y : B} {z : D} (hi : i ≤ b) (hy : y ≤ b) (hz : f y ≤ z) :
    gap i y - gap (f i) z ≤ rk b - rk y - gap (f b) z := by
  rw [gf, gf, gap, gap, gap]
  have k := rk_mono (show i ⊓ g z ⊔ y ≤ b ⊓ g z from
    sup_le (inf_le_inf_right _ hi) (le_inf hy ((gf.galois _ _).mp hz)))
  have h := rk_sup_add_rk_inf (i ⊓ g z) y
  rw [inf_assoc, inf_eq_right.mpr ((gf.galois _ _).mp hz)] at h
  linear_combination k - h

end

variable {R : Arith} {K : Sky} (S : Seat R K) (C : R.Bundle)

/-- Relative kernel length on a window at p, for radix q.
Family Y is the denominator; assumed carried along radices. -/
def loss (p q : Nat.Primes) (X Y : S.Ink C) (v w a b : ℝ) : ℝ :=
  rk (S.sp C w p a b (X w)) - rk (S.sp C w p a b (Y w)) -
    gap (S.radWin C q v w p a b (S.sp C w p a b (X w))) (S.sp C v p a b (Y v))

/-- Kernel length on full aperture. -/
def toll (F : Profile K.G) (p q : Nat.Primes) (v w a b : ℝ) : ℝ :=
  S.loss C p q (fun i => S.slot C i F) (fun _ => ⊥) v w a b

variable {S C} {p q r : Nat.Primes} {u v w : ℝ} {F : Profile K.G} {X Y : S.Ink C}

namespace Station
variable (s : S.Station p)
include s

theorem rad_relax {x : S.Ecut C w} {y : S.Ecut C v}
    (h : S.rad C q v w x ≤ y) (a b) :
    S.radWin C q v w p a b (S.sp C w p a b x) ≤ S.sp C v p a b y :=
  (s.rad_sp ..).trans (s.sp_mono _ _ _ _ h)

omit s in
theorem loss_eq (p q) (X Y : S.Ink C) (v w a b) :
    S.loss C p q X Y v w a b =
      rk (S.sp C w p a b (X w) ⊓ S.radBack C q v w p a b (S.sp C v p a b (Y v))) -
      rk (S.sp C w p a b (Y w)) := by
  rw [loss, (S.ferry_radWin ..).gc, gap]
  abel

theorem loss_rad_triangle (hs : S.Valid) (hq : q ∈ S.t.uses)
    (hu : 0 ≤ u) (h : u ≤ v) (g : v ≤ w)
    (hx : S.rad C q v w (X w) ≤ X v) (hy : S.rad C q u v (Y v) ≤ Y u)
    (hxy : Y v ≤ X v) (a b) :
    S.loss C p q X Y u w a b ≤ S.loss C p q X Y v w a b + S.loss C p q X Y u v a b := by
  rw [loss, loss, loss, ← hs.radWin_trans C hq hu h g]
  linear_combination subgap (S.ferry_radWin ..).gc
    (s.rad_relax hx a b) (s.sp_mono _ _ _ _ hxy) (s.rad_relax hy a b)

theorem toll_eq (C) (F) (q) (v w a b) :
    S.toll C F p q v w a b =
      rk (S.aper C w p a b F) - rk (S.radWin C q v w p a b (S.aper C w p a b F)) := by
  rw [toll, loss, s.sp_bot, s.sp_bot, gap, inf_bot_eq, rk_ap_bot, rk_ap_bot,
    sub_zero, sub_zero]
  rfl

theorem toll_nonneg (C) (F) (q) (v w a b) : 0 ≤ S.toll C F p q v w a b := by
  rw [s.toll_eq]
  exact sub_nonneg.mpr ((S.ferry_radWin ..).rk_le _)

theorem toll_rad_triangle (hs : S.Valid) (g : S.Generic) (hq : q ∈ S.t.uses)
    (hu : 0 ≤ u) (h : u ≤ v) (k : v ≤ w) (a b) :
    S.toll C F p q u w a b ≤ S.toll C F p q v w a b + S.toll C F p q u v a b :=
  s.loss_rad_triangle hs hq hu h k (X := fun i => S.slot C i F)
    (Y := fun _ => ⊥) (g.rad_slot C hq (hu.trans h) k F).le (S.rad_bot ..).le bot_le a b

theorem rad_aper (g : S.Generic) (hq : q ∈ S.t.uses)
    (hv : 0 ≤ v) (k : v ≤ w) (a b) :
    S.radWin C q v w p a b (S.aper C w p a b F) ≤ S.aper C v p a b F :=
  s.rad_relax (g.rad_slot C hq hv k F).le a b

variable {a b c : ℝ}
open OrderDual

omit s in
theorem slide_ker (i : a ≤ b) (j : b ≤ c) :
    S.slideBack C w p a c a b ⊥ = S.slide C w p b c a c ⊤ := by
  rw [slideBack, slide, ofDual_bot, ofDual_top, Mor.push_top, Mor.pull_bot]
  exact congrArg toDual (ExactA.iff_range.mp ((S.P.place p).slide_exact i j _))

omit s in
theorem gap_prefix (i : a ≤ b) (j : b ≤ c) (x : S.Acut C w p a c) :
    gap x (S.slide C w p b c a c ⊤) = rk (S.slide C w p a c a b x) := by
  rw [← slide_ker i j, ← (S.ferry_slide ..).gc, gap, inf_bot_eq, rk_ap_bot, sub_zero]

/-- Rank after second step, bounded by rank on suffix before step
plus rank on prefix after. -/
private theorem image_le (i : a ≤ b) (j : b ≤ c) {x : S.Acut C v p a c}
    (hx : x ≤ S.aper C v p a c F) (u q) :
    rk (S.radWin C q u v p a c x) ≤ rk (S.slide C v p a c a b x) +
      rk (S.radWin C q u v p b c (S.aper C v p b c F)) := by
  let y := S.slide C v p b c a c (S.aper C v p b c F)
  have e : gap x y = rk (S.slide C v p a c a b x) := by
    rw [← gap_prefix i j, gap, gap]
    unfold y
    unfold aper at hx
    rw [aper, s.slide_sp C v i le_rfl, ← inf_assoc, inf_eq_left.mpr hx]
  have r : rk (S.radWin C q u v p a c y) =
      rk (S.radWin C q u v p b c (S.aper C v p b c F)) := by
    unfold y
    rw [← slide_radWin, (S.fast_slide _ _ _ i ..).rank]
  rw [← r, ← e]
  have k := (S.ferry_radWin C q u v p a c).gc.gap_l_le x y
  rw [gap_eq] at k
  exact (rk_mono le_sup_left).trans (sub_le_iff_le_add.mp k)

theorem rk_sized (g : S.Generic) (h : F.mass ≤ w) (a b) :
    rk (S.aper C w p a b F) = Arith.width a b * (F.mass * C.rank) := by
  rw [aper, s.rk_sp, g.rk_slot C (F.mass_nonneg.trans h), min_eq_left h]

theorem slice_aper (i : a ≤ b) (j : b ≤ c) :
    S.slide C w p a c a b (S.aper C w p a c F) = S.aper C w p a b F :=
  s.slice_sp _ _ i j _

omit s in
private theorem width_add (i : a ≤ b) (j : b ≤ c) :
    Arith.width a c = Arith.width a b + Arith.width b c := by
  unfold Arith.width
  rw [max_eq_left (sub_nonneg.mpr (i.trans j)), max_eq_left (sub_nonneg.mpr i),
    max_eq_left (sub_nonneg.mpr j)]
  abel

theorem toll_grow (C F q v w) (i : a ≤ b) (j : b ≤ c) :
    S.toll C F p q v w b c ≤ S.toll C F p q v w a c := by
  have e := s.image_le i j (le_refl (S.aper C w p a c F)) v q
  rw [s.slice_aper i j, aper, aper, aper, s.rk_sp] at e
  rw [s.toll_eq, s.toll_eq, aper, aper, s.rk_sp, s.rk_sp, width_add i j]
  linear_combination e

omit s in
private theorem image_ge {x : S.Acut C v p a c}
    (hx : x ≤ S.aper C v p a c F) (u q) :
    rk x - rk (S.radWin C q u v p a c x) ≤
      rk (S.aper C v p a c F) - rk (S.radWin C q u v p a c (S.aper C v p a c F)) := by
  rw [(S.ferry_radWin ..).rk_eq x, (S.ferry_radWin ..).rk_eq (S.aper ..),
    sub_sub_cancel, sub_sub_cancel]
  exact rk_mono (inf_le_inf_right _ hx)

/-- The concatenation-square inequality. -/
theorem toll_square (hs : S.Valid) (g : S.Generic)
    (hq : q ∈ S.t.uses) (hr : r ∈ S.t.uses)
    (hu : F.mass ≤ u) (h : u ≤ v) (k : v ≤ w) (e : v - u = w - v)
    (i : a ≤ b) (j : b ≤ c) :
    S.toll C F p q v w a b + S.toll C F p r u v b c ≤
      S.toll C F p r v w a c + S.toll C F p q u v a c := by
  have h0 := F.mass_nonneg.trans hu
  have h₁ := h0.trans h
  have x := s.image_le i j (s.rad_aper (C := C) (F := F) g hq h₁ k a c) u r
  rw [hs.radWin_comm C hr hq h0 h h e, slide_radWin, s.slice_aper i j] at x
  have y := image_ge (s.rad_aper (C := C) (F := F) g hr h₁ k a c) u q
  have hv := hu.trans h
  have hw := hv.trans k
  rw [s.rk_sized g hv] at y
  rw [s.toll_eq, s.toll_eq, s.toll_eq, s.toll_eq, s.rk_sized g hw, s.rk_sized g hv,
    s.rk_sized g hw, s.rk_sized g hv]
  linear_combination x + y - F.mass * C.rank * width_add i j

end Station

namespace Shuttle

/-- Shift a q-step [u,v] later to [v',w]. The q-loss cannot increase
if the numerator is carried into the earlier one by an auxiliary
r-shuttle, denominator carried exactly (relaxation allowed at v'). -/
theorem shift (hs : S.Valid) (hq : q ∈ S.t.uses)
    (s : S.Shuttle C r v w p F) {v' : ℝ}
    (hu : 0 ≤ u) (h : u ≤ v) (k : u ≤ v') (e : v-u = w-v')
    (bx : X w ≤ S.slot C w F) (by' : Y w ≤ S.slot C w F)
    (hx : S.rad C r v w (X w) ≤ X v) (hy : S.rad C r v w (Y w) = Y v)
    (hy' : S.rad C r u v' (Y v') ≤ Y u)
    (a b) :
    S.loss C p q X Y v' w a b ≤ S.loss C p q X Y u v a b := by
  rw [Station.loss_eq, Station.loss_eq, ← hy, ← s.rad_sp a b by',
    (s.fast a b).rank_eq (s.sub a b by')]
  apply sub_le_sub_right
  rw [← (s.fast a b).rank_eq (inf_le_left.trans (s.sub a b bx))]
  apply rk_mono
  apply le_inf
  · exact ((s.fast ..).mono inf_le_left).trans (s.station.rad_relax hx a b)
  · rw [← (S.ferry_radWin ..).gc.galois, hs.radWin_comm C hq s.use hu h k e]
    refine ((S.ferry_radWin ..).mono ?_).trans (s.station.rad_relax hy' a b)
    exact ((S.ferry_radWin ..).gc.galois ..).mpr inf_le_right

end Shuttle
end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
