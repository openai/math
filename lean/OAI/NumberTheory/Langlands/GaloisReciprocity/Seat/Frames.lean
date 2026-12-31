module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Valid
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Ferry
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Generic
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.MaskOps
import OAI.NumberTheory.Langlands.Profile.Mass
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PlacesGap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.RadixOps

/-!
# Specializing at a prime

Basic helper lemmas for specializing to an aperture
and transporting cuts via slide or radix.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

open ArithmeticIntersections OrderDual
open scoped Ac

variable {R : Arith} {K : Sky} (S : Seat R K)

/-- Can specialize. -/
def Station (p : Nat.Primes) : Prop := S.P.ValidOn {p}

variable (C : R.Bundle)

def radBack (q : Nat.Primes) (v w : ℝ) (p : Nat.Primes) (a b : ℝ)
    (X : S.Acut C v p a b) : S.Acut C w p a b :=
  toDual (((S.P.reduce p a b).map (S.radix C q v w)).push X.ofDual)

def slideBack (w : ℝ) (p : Nat.Primes) (a b a' b' : ℝ)
    (X : S.Acut C w p a' b') : S.Acut C w p a b :=
  toDual (((S.P.place p).slide a' b' a b _).push X.ofDual)

theorem ferry_radWin (q v w p a b) :
    Ferry (S.radWin C q v w p a b) (S.radBack C q v w p a b) :=
  Ferry.via _

theorem ferry_slide (w p a b a' b') :
    Ferry (S.slide C w p a b a' b') (S.slideBack C w p a b a' b') :=
  Ferry.via _

theorem fast_slide (w p) {a a' : ℝ} (h : a' ≤ a) (b X) :
    Ferry.Fast (S.slide C w p a b a' b) (S.slideBack C w p a b a' b) X :=
  Ferry.via_epic ((S.P.place p).slide_suffix_epic h b _) X

theorem slide_radWin (q v w p a b a' b' X) :
    S.slide C v p a b a' b' (S.radWin C q v w p a b X) =
      S.radWin C q v w p a' b' (S.slide C w p a b a' b' X) := by
  unfold slide radWin
  rw [ofDual_toDual, ofDual_toDual, ← Mor.seq_pull, ← Mor.seq_pull]
  exact congrArg (fun f => toDual (Mor.pull f X.ofDual))
    ((wl_seq_wr (S.radix C q v w) ((S.P.place p).windowSlide a' b' a b)).trans
      (wr_seq_wl _ _).symm)

variable {S} {p : Nat.Primes}

theorem Valid.station_used (s : S.Valid) (h : p ∈ S.t.uses) : S.Station p :=
  s.phase.tape.places.mono (Set.singleton_subset_iff.mpr h)

theorem Valid.station (s : S.Valid) (h : p ∈ S.m.retained) : S.Station p :=
  s.station_used (s.phase.subset h)

namespace Station
variable (h : S.Station p)
include h

theorem places : S.P.ValidOn {p} := h

theorem spec : (S.P.spec p).Good := h.places.spec (Set.mem_singleton _)

theorem weight : (S.P.place p).weight = 1 := h.places.weight (Set.mem_singleton _)

section
variable (w a b : ℝ)

theorem sp_mono : Monotone (S.sp C w p a b) :=
  fun _ _ k => h.places.sp_mono (Set.mem_singleton _) _ _ _ k

theorem sp_top : S.sp C w p a b ⊤ = ⊤ :=
  congrArg toDual (h.places.sp_bot (Set.mem_singleton _) _ _ _)

theorem sp_bot : S.sp C w p a b ⊥ = ⊥ :=
  congrArg toDual (h.places.sp_top (Set.mem_singleton _) _ _ _)

theorem rk_sp (x) : rk (S.sp C w p a b x) = Arith.width a b * rk x := by
  rw [sp, rk_ap, h.places.codim_sp (Set.mem_singleton _)]
  conv_rhs => rw [← toDual_ofDual x, rk_toDual, Ranked.dualOffset_eq, Sb.rk_bot, zero_add]

theorem gap_sp (x y) :
    gap (S.sp C w p a b x) (S.sp C w p a b y) ≤ Arith.width a b * gap x y := by
  rw [sp, sp, gap_toDual]
  simpa only [← gap_toDual x.ofDual y.ofDual, toDual_ofDual] using
    h.places.gap_sp (Set.mem_singleton _) a b (S.ET C w) y.ofDual x.ofDual

theorem elength_sp [Arith.EvalRank] (e : S.P.Eval p) (x) :
    e.elength (S.sp C w p a b x) = Arith.width a b * rk x := by
  have := h.spec
  have hs (x) : e.elength (S.sp C w p a b x) =
      e.len (S.win C w p a b) - Arith.width a b * rk x.ofDual :=
    congrArg (_ - ·) (e.len_sp (S.P.spec p) a b (S.ET C w) x.ofDual)
  have t := hs ⊥
  rw [h.sp_bot, e.elength_bot, ofDual_bot] at t
  rw [hs, sub_eq_zero.mp t.symm, ← mul_sub]
  conv_rhs => rw [← toDual_ofDual x, rk_toDual, Ranked.dualOffset_eq, Sb.rk_bot, zero_add]

theorem integral_elength (x) :
    (∫ e : S.P.Eval p, e.elength x ∂(S.P.place p).law) =
      rk (x : S.Acut C w p a b) := by
  rw [Arith.Place.integral_elength, h.weight, div_one]

end

theorem rad_sp (q v w a b X) :
    S.radWin C q v w p a b (S.sp C w p a b X) ≤
      S.sp C v p a b (S.rad C q v w X) := by
  refine Mor.push_le_iff.mp
    (h.places.push_sp_le (Set.mem_singleton _) _ _
      (A := S.ET C v) (B := S.ET C w) (X := (S.rad C q v w X).ofDual) (Y := X.ofDual)
      (S.radix C q v w) ?_)
  rw [map_radix]
  exact Mor.push_le_iff.mpr le_rfl

theorem slide_sp (w) {a b a' b'} (ha : a' ≤ a) (hb : b' ≤ b) (X) :
    S.slide C w p a b a' b' (S.sp C w p a b X) =
      S.sp C w p a' b' X ⊓ S.slide C w p a b a' b' ⊤ := by
  have := h.spec
  rw [slide, slide, ofDual_top, Mor.pull_bot]
  exact congrArg toDual ((S.P.spec p).slide_pull_sp ha hb _ X.ofDual)

theorem slice_sp (w) {a b b'} (ha : a ≤ b') (hb : b' ≤ b) (X) :
    S.slide C w p a b a b' (S.sp C w p a b X) =
      S.sp C w p a b' X := by
  have := h.spec
  exact congrArg toDual ((S.P.spec p).slide_prefix_pull_sp ha hb _ X.ofDual)

end Station

/-- A radix shift transporting an aperture isomorphically.
It suffices to check it maps the whole aperture onto its counterpart. -/
structure Shuttle (S : Seat R K) (C : R.Bundle) (q : Nat.Primes)
    (v w : ℝ) (p : Nat.Primes) (F : Profile K.G) : Prop where
  gen : S.Generic
  station : S.Station p
  use : q ∈ S.t.uses
  broad : F.mass ≤ v
  le : v ≤ w
  carry (a b) : S.radWin C q v w p a b (S.aper C w p a b F) = S.aper C v p a b F

namespace Shuttle

variable {C} {q : Nat.Primes} {v w : ℝ} {F G : Profile K.G}
variable (s : S.Shuttle C q v w p F)
include s

theorem nonneg : 0 ≤ v := F.mass_nonneg.trans s.broad

theorem nonneg' : 0 ≤ w := s.nonneg.trans s.le

theorem fast (a b) :
    Ferry.Fast (S.radWin C q v w p a b) (S.radBack C q v w p a b)
      (S.aper C w p a b F) := by
  apply (S.ferry_radWin ..).fast
  rw [s.carry, aper, aper, s.station.rk_sp, s.station.rk_sp,
    s.gen.rk_slot' s.broad, s.gen.rk_slot' (s.broad.trans s.le)]

variable {X Y : S.Ecut C w}

theorem sub (a b) (hx : X ≤ S.slot C w F) :
    S.sp C w p a b X ≤ S.aper C w p a b F :=
  s.station.sp_mono _ _ _ _ hx

theorem rad_sp (a b) (hx : X ≤ S.slot C w F) :
    S.radWin C q v w p a b (S.sp C w p a b X) =
      S.sp C v p a b (S.rad C q v w X) := by
  refine eq_of_le_of_rk_ge (s.station.rad_sp ..) ?_
  rw [(s.fast a b).rank_eq (s.sub _ _ hx),
    s.station.rk_sp, s.station.rk_sp, s.gen.rk_rad C s.use s.broad s.le hx]

theorem mono (h : G.toFun ≤ᵐ[K.κ] F) : S.Shuttle C q v w p G where
  gen := s.gen
  station := s.station
  use := s.use
  broad := (mass_le h).trans s.broad
  le := s.le
  carry a b := by
    rw [aper, s.rad_sp a b (s.gen.slot_mono C s.nonneg' h),
      s.gen.rad_slot C s.use s.nonneg s.le]
    rfl

theorem sp_read (a b) {x} (hx : S.Read C F x) (hv : F.mass < v) :
    S.radWin C q v w p a b (S.sp C w p a b (x w)) =
      S.sp C v p a b (x v) := by
  rw [s.rad_sp a b (hx.le_slot (hv.trans_le s.le)), hx.rad s.use hv s.le]

theorem elength_inf (a b) (e : S.P.Eval p)
    (hx : X ≤ S.slot C w F) (hy : Y ≤ S.slot C w F) :
    e.elength (S.sp C v p a b (S.rad C q v w X) ⊓ S.sp C v p a b (S.rad C q v w Y)) =
      e.elength (S.sp C w p a b X ⊓ S.sp C w p a b Y) := by
  rw [← s.rad_sp a b hx, ← s.rad_sp a b hy,
    ← (s.fast a b).inf (s.sub _ _ hx) (s.sub _ _ hy)]
  exact ((s.fast ..).smaller (inf_le_left.trans (s.sub _ _ hx))).elength e

end Shuttle

end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
