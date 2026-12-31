module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Cadence
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Calibration.Stabilize
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Cut

/-!
# Cell gauges

The three stabilized measurements on a cell: length, squared norm,
cadence. All measurements here are normalized per unit rate and use
temperature one. The length measurement doesn't depend on smoothing.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN

def Cell.line (c : Cell) : Box Unit := fun _ => c

namespace Calibration

variable (H : Geo finiteKit) (w : ℝ)

def length (c : Cell) : ℝ :=
  lon (c.thermal H 1) / w - Real.log c.w

def energy (u : Option Scale) (c : Cell) : ℝ :=
  dist (c.line.state H (u.map smooth) 1) 0 ^ 2 / w - Real.log c.w

def pace (s : Scale) (c : Cell) : ℝ :=
  c.line.cadence H (some (smooth s)) 1 / √w

variable {H w}


lemma card_bin (c : Cell) : (Nat.card c.line.Bin : ℝ) = c.w := by
  rw [Box.card_bin, Fintype.prod_unique]; rfl

section
variable (g : Good H w)
include g

lemma length_nonpos (c : Cell) : length H w c ≤ 0 := by
  rw [length, sub_nonpos, div_le_iff₀' g.pos, c.thermal_eq]
  refine (lon_average ..).trans ?_
  rw [Cell.pre, lon_push, lon_tens, lon_anchor, g.rate, lon_zero, one_mul, add_zero]
  change _ * Real.log (Nat.card (Fin _)) ≤ _
  rw [Nat.card_fin]

lemma energy_nonpos (u) (c : Cell) : energy H w u c ≤ 0 := by
  have := g.split
  rw [energy, sub_nonpos, div_le_iff₀' g.pos, ← Box.W_zero]
  have h := c.line.norm_W_le H (u.map smooth) 1 0
  rw [Box.thermal_eq] at h
  refine (pow_le_pow_left₀ dist_nonneg (h.trans (dist_average_zero _ _ zero_le_one)) 2).trans ?_
  rw [Box.pre, dist_push_zero, dist_tens_zero_sq, dist_anchor_zero_sq, g.rate, one_pow, one_mul,
    dist_self, zero_pow (by decide), add_zero]
  rw [← card_bin]
end

private structure Accounts {L : Lab finiteKit} (w t : ℝ) (u : Option Scale) (c : Cell)
    (x : State H L) : Prop where
  len : lon x = w * (length H w c + t)
  energy_eq : dist x 0 ^ 2 = w * (energy H w u c + t)


variable {r t : ℝ} {c c' : Cell} {u : Option Scale}
variable {L : Lab finiteKit} {x y : State H L}

private lemma accounts (g : Good H w) :
    Accounts w (Real.log c.w) u c (c.line.W H (u.map smooth) 1 0) where
  len := by
    rw [length, sub_add_cancel, mul_div_cancel₀ _ g.pos.ne', Box.lon_W, Box.thermal, lon_tensPi,
      Fintype.sum_unique]; rfl
  energy_eq := by rw [Box.W_zero, energy, sub_add_cancel, mul_div_cancel₀ _ g.pos.ne']

private lemma accounts_pad (g : Good H w) (p : c.line.Cut c'.line) :
    Accounts w (Real.log c'.w) u c
      ((p.levels.pad H 1 M).app (c.line.W H (u.map smooth) 1 0)) := by
  have e := p.log
  rw [card_bin, card_bin] at e
  rw [e, Levels.pad_app]
  constructor
  · rw [lon_push, lon_tens, lon_tens, lon_zero, lon_anchor, g.rate, (accounts g).len]
    ring
  · rw [dist_push_zero, dist_tens_zero_sq, dist_tens_zero_sq, dist_self, dist_anchor_zero_sq,
      g.rate,
      (accounts g).energy_eq]
    ring

private lemma Accounts.radius (h : Accounts w t u c x) (g : Good H w)
    (rp : 0 < r) (ht : t ≤ (8 * r) ^ 2) : dist x 0 ≤ 8 * r * √w := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt g.pos.le, h.energy_eq, mul_comm _ w]
  exact mul_le_mul_of_nonneg_left (by linarith [energy_nonpos g u c]) g.pos.le


private lemma scalar (g : Good H w) (rp : 0 < r) :
    (1280 / r ^ 2 * √w) * (16 * r * √w) = w * (20480 / r) := by
  field_simp
  rw [Real.sq_sqrt g.pos.le]
  ring

private lemma abs_mul_of_nonneg (a : ℝ) (h : 0 ≤ w) : |w * a| = w * |a| := by
  rw [abs_mul, abs_of_nonneg h]

private lemma energy_est (g : Good H w) (rp : 0 < r) (ht : t ≤ (8 * r) ^ 2)
    (hx : Accounts w t u c x) (hy : Accounts w t u c' y)
    (h : dist y x ≤ 1280 / r ^ 2 * √w) :
    |energy H w u c' - energy H w u c| ≤ 20480 / r := by
  apply (mul_le_mul_iff_right₀ g.pos).mp
  rw [← abs_mul_of_nonneg _ g.pos.le,
    show w * (energy H w u c' - energy H w u c) = dist y 0 ^ 2 - dist x 0 ^ 2 from by
      rw [hy.energy_eq, hx.energy_eq]; ring,
    sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ dist y 0 + dist x 0), mul_comm]
  rw [← scalar g rp]
  gcongr
  · exact (abs_dist_sub_le ..).trans h
  · linarith only [hy.radius g rp ht, hx.radius g rp ht]

private lemma length_est (g : Good H w) (rp : 0 < r)
    (hl : Real.log (Nat.card L) ≤ (16 * r) ^ 2)
    (hx : Accounts w t u c x) (hy : Accounts w t u c' y)
    (h : dist y x ≤ 1280 / r ^ 2 * √w) :
    |length H w c' - length H w c| ≤ 20480 / r := by
  apply (mul_le_mul_iff_right₀ g.pos).mp
  rw [← abs_mul_of_nonneg _ g.pos.le,
    show w * (length H w c' - length H w c) = lon y - lon x from by
      rw [hy.len, hx.len]; ring, ← scalar g rp]
  refine (abs_lon_sub_le ..).trans (mul_le_mul h ?_ (by positivity) (by positivity))

  rw [g.rate]
  apply (Real.sqrt_le_iff).mpr
  rw [mul_pow, Real.sq_sqrt g.pos.le, mul_comm _ w]
  exact ⟨by positivity, mul_le_mul_of_nonneg_left hl g.pos.le⟩


private lemma log_bound {n : ℕ+} (hr : 1 ≤ r) (h : n.val ≤ (128 * r ^ 6) ^ 2) :
    Real.log n.val ≤ (8 * r) ^ 2 := by
  refine (Real.log_le_log (by positivity) h).trans ?_
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity),
    show (128:ℝ) = 2 ^ 7 by norm_num, Real.log_pow, Real.log_pow]
  push_cast
  nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
    Real.log_le_sub_one_of_pos (one_pos.trans_le hr)]

private lemma log_letter (h : Step 1 r c c') :
    Real.log (Nat.card (c'.line.noise.lab.prod M)) ≤ (16 * r) ^ 2 := by
  have d : Nat.card c'.line.Depth = c'.depth.val := by
    rw [Box.card_depth, Fintype.prod_unique]; rfl
  change Real.log (Nat.card (c'.line.Noise × Bool)) ≤ _
  rw [Nat.card_prod, Box.card_noise, d, Nat.cast_mul, Nat.cast_mul, card_bin,
    show (Nat.card Bool : ℝ)=2 by simp]
  unfold Cell.w
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  nlinarith only [h.one, log_bound h.one (h.bins.bound rfl), log_bound h.one (h.depth.bound rfl),
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

lemma support (d : den u ∣ c.depth) : c.line.Supports (u.map smooth) := by
  intro s e
  cases u with
  | none => cases e
  | some v =>
    cases e
    exact PNat.dvd_iff.mp d


private lemma small {n : ℕ+} (hr : 1 ≤ r) (h : r ^ 6 ≤ n.val) :
    1 ≤ (r ^ 6)⁻¹ * n.val := by
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
  exact h

variable [ReadingComparisonResults]

private lemma link (g : Good H w) (h : Step (den u) r c c') :
    let m := u.map smooth
    ∃ p : c.line.Cut c'.line,
      dist (c'.line.W H m 1 0) ((p.levels.pad H 1 M).app (c.line.W H m 1 0)) ≤
        1280 / r ^ 2 * √w ∧
      |c'.line.cadence H m 1 /√w - c.line.cadence H m 1 /√w| ≤ 20480 / r := by
  intro m
  obtain ⟨a, ha⟩ := h.bins.dvd
  obtain ⟨b, hb⟩ := h.depth.dvd
  let p : c.line.Cut c'.line := fun _ => ⟨a, b, ha, hb⟩
  have rp := one_pos.trans_le h.one
  have pos : 0 < (r ^ 6)⁻¹ := by positivity
  have le : (r ^ 6)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h.one)
  have fine := p.fine pos.le (fun _ => h.bins.large.imp_right (small h.one))
    (fun _ => h.depth.large.imp_right (small h.one))
  have s := support h.depth.support
  have s' := support (h.depth.support.trans h.depth.dvd)
  have dc : dimCost Unit = 2 := by norm_num [dimCost]
  refine ⟨p, ?_, ?_⟩
  · refine (Levels.wave g zero_le_one pos.le le fine s s' 0 (by simp)).trans ?_

    rw [dc, Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul rp.le]
    norm_num
    exact le_of_eq (by ring)
  · have wp := Real.sqrt_pos.mpr g.pos
    rw [← sub_div, abs_div, abs_of_pos wp, div_le_iff₀ wp]
    refine (g.cadence_change pos le fine s s' zero_le_one).trans ?_
    rw [dc, Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul rp.le,
      mul_one, div_eq_mul_inv (20480:ℝ)]
    norm_num
    gcongr
    norm_num


lemma stable_length (g : Good H w) :
    Stable (den none) 20480 (length H w) where
  nonneg := by norm_num
  le h := by
    obtain ⟨p, d, _⟩ := link g h
    exact length_est g (one_pos.trans_le h.one) (log_letter h)
      (accounts_pad g p) (accounts g) d

lemma stable_energy (g : Good H w) (u) :
    Stable (den u) 20480 (energy H w u) where
  nonneg := by norm_num
  le h := by
    obtain ⟨p, d, _⟩ := link g h
    exact energy_est g (one_pos.trans_le h.one) (log_bound h.one (h.bins.bound rfl))
      (accounts_pad g p) (accounts g) d

lemma stable_pace (g : Good H w) (s) :
    Stable (den (some s)) 20480 (pace H w s) where
  nonneg := by norm_num
  le h := by
    obtain ⟨_, _, d⟩ := link g h
    exact d

abbrev cost : ℝ := 8 * 20480

lemma cal_length (g : Good H w) :
    Calibrated none cost (length H w) (cLen H w) := by
  obtain ⟨x, hx⟩ := (stable_length g).exists_calibrated
  have e : cLen H w = x := by
    refine (congrArg (Filter.limUnder _) (funext fun k => ?_)).trans hx.lim.limUnder_eq
    have d : (cells k none).w = k + 1 := Nat.cast_add_one _
    rw [length, d]
  exact e.symm ▸ hx


lemma cal_energy (g : Good H w) (u) :
    Calibrated u cost (energy H w u) (c2 H w u) := by
  obtain ⟨x, hx⟩ := (stable_energy g u).exists_calibrated
  have e : c2 H w u = x := by
    refine (congrArg (Filter.limUnder _) (funext fun k => ?_)).trans hx.lim.limUnder_eq
    have d : (cells k u).w = k + 1 := Nat.cast_add_one _
    rw [energy, d];rfl
  exact e.symm ▸ hx

lemma cal_pace (g : Good H w) (s) :
    Calibrated (some s) cost (pace H w s) (speed H w s / s.d.val) := by
  obtain ⟨x, hx⟩ := (stable_pace g s).exists_calibrated
  have e : speed H w s = x * s.d.val := by
    refine (congrArg (Filter.limUnder _) (funext fun k => ?_)).trans
      (hx.lim.mul_const _).limUnder_eq
    dsimp only
    rw [pace, Box.cadence, Box.W_zero]
    let b := boxes k (some s)
    let d := dist (b.state H (some (smooth s)) 1) (b.W H (some (smooth s)) 1 1)
    change d / √w / s.η = d / s.beat / √w * s.d.val
    unfold Scale.η Scale.beat
    rw [one_div, div_inv_eq_mul, div_inv_eq_mul]
    ring
  rwa [e, mul_div_cancel_right₀ _ (by positivity)]


lemma len_sign (g : Good H w) : cLen H w ≤ 0 :=
  le_of_tendsto' (cal_length g).lim (fun _ => length_nonpos g _)

lemma energy_sign (g : Good H w) (u) : c2 H w u ≤ 0 :=
  le_of_tendsto' (cal_energy g u).lim (fun _ => energy_nonpos g u _)

lemma speed_sign (g : Good H w) (s) : 0 ≤ speed H w s := by
  have p : (0:ℝ) ≤ speed H w s / s.d.val :=
    ge_of_tendsto' (cal_pace g s).lim
      (fun _ => div_nonneg Box.cadence_nonneg (by positivity))
  rwa [le_div_iff₀ (by positivity), zero_mul] at p

lemma speed_le (g : Good H w) (s) : speed H w s ≤ 8 * s.d.val := by
  rw [← div_le_iff₀ (by positivity : (0:ℝ)<s.d.val)]
  refine le_of_tendsto' (cal_pace g s).lim (fun k => ?_)
  rw [pace, div_le_iff₀ (Real.sqrt_pos.mpr g.pos)]
  exact (g.cadence_le zero_le_one).trans (by rw [mul_one])

lemma energy_ge (g : Good H w) (u) : -cost ≤ c2 H w u := by
  let c : Cell := ⟨1, den u⟩
  have a := (cal_energy g u).le le_rfl (Big.one (c:=c) (dvd_refl _))
  have wone : c.w = 1 := Nat.cast_one
  have e : 0 ≤ energy H w u c := by
    rw [energy, wone, Real.log_one, sub_zero]
    exact div_nonneg (sq_nonneg _) g.pos.le
  linarith only [(abs_le.mp a).2, e]


lemma len_ge (g : Good H w) : -cost ≤ cLen H w := by
  let c : Cell := ⟨1, 1⟩
  have a := (cal_length g).le le_rfl (Big.one (c:=c) (dvd_refl _))
  have r : (Nat.card c.noise.lab : ℝ) = 1 := by
    change (Nat.card (Fin 1) : ℝ) = 1; simp
  have l := abs_lon_le (c.thermal H 1)
  rw [g.rate, r, Real.log_one, mul_zero, Real.sqrt_zero, mul_zero,
    abs_nonpos_iff] at l
  rw [length, show c.w = 1 from Nat.cast_one, l, Real.log_one, zero_div] at a
  linarith only [(abs_le.mp a).2]

end Calibration
end OAI.NumberTheory.Langlands.LatticeModifications.Compression
