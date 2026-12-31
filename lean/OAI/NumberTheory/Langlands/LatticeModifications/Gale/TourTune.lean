module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourLead
public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourAir

/-!
# Calibrating

Normalized, with height and exponential shift factored off.
The conditions below will all hold for large M (C sufficiently large).
The number of spiral laps is logarithmic in M.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open Real Digit Fr

def laps (p : Nat.Primes) (m : Micro) := ⌈(700 / logP p) * m.lg⌉₊

lemma laps_ge (p : Nat.Primes) (m : Micro) :
    shrink p (laps p m) ≤ (m.M ^ 700)⁻¹ := by
  rw [shrink, inv_pow]
  apply inv_anti₀ (by positivity)
  rw [← log_le_log_iff (by positivity) (by exact pow_pos (Nat.cast_pos.mpr p.prop.pos) _),
    log_pow, log_pow]
  change ((700 : ℕ) : ℝ) * m.lg ≤ (laps p m : ℝ) * logP p
  rw [← div_le_iff₀ (logP_pos p.val), mul_div_right_comm]
  push_cast
  exact Nat.le_ceil _

structure AirPlan where
  p : Nat.Primes
  n : ℕ
  j : ℕ
  K : ℝ
  N : ℕ
  B : ℝ

namespace AirPlan

variable (s : AirPlan) (ι : Type) [Fintype ι] (m : Micro)

abbrev A := air s.p s.K

def k := (drum s.p (laps s.p m) s.j s.N).k

def pad := Clasp.pad s.p ι (s.k m)

def main := 2 * Bell.factor ι * s.B * s.A * (4 * ((s.j : ℝ) + 1))

def aux := 4 * Bell.factor ι * s.B * s.A * s.N * 2

def tail := s.aux ι * (m.M ^ 700)⁻¹

def gross := s.tail ι m + s.main ι

def fuel (a : Slice) : Fuel where
  k := s.k a.m
  core := (s.A * exp (-a.shift)) * (4 * ((s.j : ℝ) + 1))
  slow := (s.A * exp (-a.shift)) * ((s.N : ℝ) * (2 * (a.m.M ^ 700)⁻¹))

structure Tune (err C : ℝ) : Prop where
  soft : ((s.j : ℝ) * 2 + 1) * (s.A * (2 * (m.M ^ 700)⁻¹ * ((s.j : ℝ) * s.n))) ≤ err / 2
  room : 2 * s.gross ι m * m.lg ^ 4 ≤ m.M ^ (1 / 10 : ℝ)
  thick : max s.K 1 * (s.p.val : ℝ) ^ s.k m ≤ m.coarse
  width : s.pad ι m * s.gross ι m ≤ m.M ^ (0.0001 : ℝ)
  speed : s.pad ι m ≤ m.M ^ 10
  short : s.aux ι * m.lg ^ 4 ≤ m.M ^ 50
  cap : Fintype.card ι * (s.gross ι m + s.k m * s.tail ι m) * logP s.p ≤ C
  noise : s.k m * (Fintype.card ι * s.tail ι m) * logP s.p ≤ err / 2

lemma fuel_ok (a) : (s.fuel a).Ok := by
  have := air_pos s.p s.K
  constructor <;> simp only [fuel, A] <;> positivity

lemma limits {z : ℝ} {a : Slice} (h : z ≤ s.A * exp (-a.shift)) :
    (drum s.p (laps s.p a.m) s.j s.N).Bounds (s.fuel a) z where
  count := le_rfl
  core := mul_le_mul_of_nonneg_right h (by unfold drum; dsimp; positivity)
  slow := by
    have : 0 < s.A := air_pos ..
    have hv := shrink_nn s.p (laps s.p a.m)
    simp only [drum, fuel]; gcongr
    exact laps_ge ..

lemma gear (a : Slice) (W : World) (h : s.B = W.B) :
    (s.fuel a).gear W (Bell.factor ι) =
      ⟨s.k a.m, s.gross ι a.m * exp (-a.shift) * W.H, s.tail ι a.m * exp (-a.shift) * W.H⟩ := by
  simp only [fuel, Fuel.gear, Fuel.reserve, stretch, gross, tail, aux, main, h, World.U]
  congr 1 <;> ring

variable {s ι m} {W : World} {a : Slice}

lemma cal (hw : W.Ok) (h : a.Scheduled) (hb : s.B = W.B) (hk : s.K = W.K)
    (t : s.Tune ι a.m W.err W.C) :
    Cal s.p ι W a ((s.fuel a).gear W (Bell.factor ι)) := by
  have hB : 0 < s.B := hb.symm ▸ hw.B_pos
  have hA : 0 < s.A := air_pos ..
  have hp := logP_pos s.p.val
  have hQ : 0 < Bell.factor ι := by unfold Bell.factor; positivity
  have hH := hw.H
  have ha := h.pos
  have he : exp (-a.shift) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr h.shift)
  have ht : 0 ≤ s.tail ι a.m := by unfold tail aux; positivity
  have hg : 0 ≤ s.gross ι a.m := by unfold gross main; positivity
  have hd : 0 ≤ s.pad ι a.m := by unfold pad Clasp.pad; positivity
  have hl : W.botDur a < W.topDur a := by
    unfold World.botDur World.topDur Micro.short Micro.long
    rw [← rpow_natCast]
    have : 1 < a.m.M := (one_lt_exp_iff.mpr zero_lt_one).trans a.m.gt
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right
      (rpow_lt_rpow_of_exponent_lt this (by norm_num)) hH) ha
  rw [s.gear ι a W hb]
  refine ⟨hw, ?_, hl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    <;> simp only [World.botDur, World.topDur, Micro.short, Micro.long, Micro.offsets, ← hk,
      show Clasp.pad s.p ι (s.k a.m) = s.pad ι a.m from rfl]
  · refine ⟨by positivity, ?_, hl.le⟩
    rw [← two_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hH.le
    calc
      _ ≤ 2 * s.gross ι a.m := mul_le_of_le_one_right (by positivity) he
      _ ≤ (a.m.lg ^ 4)⁻¹ * a.m.M ^ (1 / 10 : ℝ) := by
        rw [le_inv_mul_iff₀ (by positivity), mul_comm (a.m.lg ^ 4)]
        exact t.room
      _ ≤ _ := by gcongr; exact h.lo
  · positivity
  · refine (le_max_left ..).trans ((le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ ?_)).trans t.thick)
    exact one_le_two.trans (Spiral.two _)
  · exact (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)).trans t.thick
  · rw [← mul_assoc, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hH.le
    exact (mul_le_of_le_one_right (by positivity) he).trans t.width
  · calc
      _ ≤ a.m.M ^ 10 * (1 * (a.m.M ^ 50 * W.H)) := by gcongr; exact t.speed; exact h.hi
      _ = _ := by ring
  · have hu : s.aux ι ≤ a.amp * a.m.M ^ 50 := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h.lo (by positivity))
      rw [le_inv_mul_iff₀ (by positivity), mul_comm]
      exact t.short
    calc
      _ ≤ s.tail ι a.m * W.H := by gcongr; exact mul_le_of_le_one_right ht he
      _ ≤ ((a.amp * a.m.M ^ 50) * (a.m.M ^ 700)⁻¹) * W.H := by unfold tail; gcongr
      _ = _ := by ring
  · calc
      _ = (Fintype.card ι * (s.gross ι a.m + s.k a.m * s.tail ι a.m) * logP s.p) *
          W.H * exp (-a.shift) := by ring
      _ ≤ _ := by gcongr; exact t.cap
  · calc
      _ = (s.k a.m * (Fintype.card ι * s.tail ι a.m) * logP s.p) *
          W.H * exp (-a.shift) := by ring
      _ ≤ W.err / 2 * W.H * exp (-a.shift) := by gcongr; exact t.noise
      _ = _ := by ring

end AirPlan

open FieldSetup Real Digit Fr
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {X : Sheet p}
  {W : World} {r A : ℝ}

abbrev World.airPlan (S : FieldSetup F) (p : Nat.Primes) (W : World) : AirPlan :=
  ⟨p, S.n, legCount S, W.K, W.N, W.B⟩

namespace Song
variable {s : Song l}

abbrev ClearFor (s : Song l) (W : World) :=
  (W.airPlan S p).Tune s.Axis s.slice.m W.err W.C

lemma Booked.soft (h : s.Booked W.K) (t : s.ClearFor W) :
    s.Soft W (laps p s.slice.m) (air p W.K) := by
  have := air_pos p W.K
  refine ⟨this.le, h.mass, ?_⟩
  have e := laps_ge p s.slice.m
  refine le_trans ?_ t.soft
  simp only [AirPlan.A]
  gcongr

lemma Booked.runway (h : s.Booked W.K) (hw : W.Ok) (t : s.ClearFor W) :
    s.Runway (drum p (laps p s.slice.m) (legCount S) W.N)
      ((W.airPlan S p).fuel s.slice) W where
  ready := h.ready
  bounds hu _ ha := AirPlan.limits (W.airPlan S p) (a := s.slice) (h.rate hu ha)
  ok := AirPlan.fuel_ok ..
  cal := AirPlan.cal (s := W.airPlan S p) hw h.slice rfl rfl t

end Song

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
