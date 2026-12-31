module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Marks.Pan
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Marks.Invoice
public import OAI.NumberTheory.Langlands.LatticeModifications.Pie.Boost

/-!
# One pie job: pricing and design

Specifies how much of a pie command to launch in a pan.
An inserting job uses width (per dose) equal to requested portion of
its wage amount divided by amplification factor. We may instead just
ask for normal comparison at given width. Either way we get the normal
price with exposures multiplied by stock use (width times load).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Marks.Pan

open Engine Pie Real

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {a : S.QuakeShape} {M : Marks a}
    (P : M.Pan)

structure Kit (b : ℕ) where
  lever : Lever
  gear : P.Rows → Gear b

structure Slice (P : M.Pan) (b : ℕ) extends M.Command b where
  wage : ℝ
  limit : ℝ := 0
  run : Bool := true
  portion : ℝ := 1
  pad : ℝ := 0

def charge (price : M.Atom → ℝ) :=
  ∑ i, ∑ w, (P.slab w).mass * price (P.mark w i)

def normal (cost : P.Cut → ℝ) :=
  ∑ w, (P.slab w).mass * cost w

abbrev Hues := Engine.Hues P.pair (S.Idx P.k)

variable {P} {b : ℕ}

namespace Kit

variable (k : P.Kit b)

def score (q) (s : M.Song b) :=
  ∑ i, ∑ w, (P.slab w).length * (k.gear i).score k.lever q (P.tape s w i)

def tip (s : M.Song b) :=
  k.lever.rise 0 * ∑ i, ∑ w, (P.slab w).length * (k.gear i).trial (P.tape s w i) 0


def buf (q : ℝ) := buffer b q (k.lever.rise 0)

structure Fits (q L K : ℝ) : Prop where
  one : 1 ≤ K
  rise : k.lever.rise 0 ≤ K
  boost : 100 * Pie.boost b q * L ≤ K
  shear : |(S.extraExp : ℝ)| ≤ K
  dim : P.dim ≤ K
  stop (w) : exp (P.slab w).stop ≤ K
  depth : k.buf q * Pie.boost b q * L ≤ K
  start (w) : exp (-(P.slab w).start) * k.buf q * Pie.boost b q * L ≤ K
  loss : 1 * q^P.dim * L ≤ K
  endLoss (w) : 10 * exp (P.slab w).stop * q^P.dim * L ≤ K

open Filter

lemma eventually_fits (q L) : ∀ᶠ K in atTop, k.Fits q L K := by
  have c (f : P.Cut → ℝ) : ∀ᶠ K in atTop, ∀ w, f w ≤ K :=
    eventually_all.mpr (fun _ => eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (k.lever.rise 0),
    eventually_ge_atTop (100 * boost b q * L), eventually_ge_atTop |(S.extraExp : ℝ)|,
    eventually_ge_atTop (P.dim:ℝ), c (fun w => exp (P.slab w).stop),
    eventually_ge_atTop (k.buf q * boost b q * L),
    c (fun w => exp (-(P.slab w).start) * k.buf q * boost b q * L),
    eventually_ge_atTop (1 * q^P.dim * L), c (fun w => 10*exp (P.slab w).stop*q^P.dim*L)]
  exact fun _ => Fits.mk

end Kit


namespace Slice

variable (e : P.Slice b)

structure Valid (L B : ℝ) : Prop extends e.toCommand.Regular B where
  wage : e.wage ∈ Set.Icc L⁻¹ L
  portion : e.portion ∈ Set.Icc (0:ℝ) 1
  limit : e.limit ∈ Set.Icc (0:ℝ) B
  pad : e.pad ∈ Set.Icc (0:ℝ) L
  unary : P.pair = false → e.limit = 0

def unitWidth (q) := if e.run then e.portion * e.wage / boost b q else e.pad

def width (q) := e.dose * e.unitWidth q

def use (q) := e.unitWidth q * load b q P.pair e.run

def fare (k : P.Kit b) (q t) (i : M.Invoice b) (cost : P.Cut → ℝ) :=
  e.dose * (e.use q * P.normal cost +
    if e.run then e.portion * (
      e.wage * P.charge i.price + (t*e.tax) * (k.score q e.aim - k.score q i.song))
    else 0)

def control (p : Nat.Primes) (D : ℕ) (k : P.Kit b) (hue : P.Hues) (u : ℝ) :
    Control b P.pair (S.Idx P.k) where
  T := boost b (zoom p D) / e.wage * (u * e.tax)
  G := u * e.limit
  lever := k.lever
  gear := k.gear
  shear := (p.val:ℚ)^S.extraExp
  hues := hue
  Cell := P.Cut
  slab := P.slab
  rank := P.rank
  goal := P.tape e.aim

variable {q L B : ℝ}

lemma use_unary (hq : Big b q) (h : P.pair = false) (hr : e.run = true) :
    e.use q = e.portion * e.wage := by
  simp [use, unitWidth, hr, h, hq.unary, hq.boost_pos.ne']


lemma use_pair (hq : Big b q) (h : P.pair = true) (hr : e.run = true) :
    e.use q = e.portion * e.wage * (1 + 2*b/(q-1)) := by
  simp [use, unitWidth, hr, h, hq.pair, ← mul_assoc, hq.boost_pos.ne']

lemma use_pad (hr : e.run = false) : e.use q = e.pad := by
  simp [use, unitWidth, hr, load]

namespace Valid

variable {e} (h : e.Valid L B) (hL : 1 ≤ L)
include h hL

lemma wage_pos : 0 < e.wage :=
  (inv_pos.mpr (zero_lt_one.trans_le hL)).trans_le h.wage.1

lemma width_range (hq : Big b q) : e.width q ∈ Set.Icc 0 (e.dose * L) := by
  have hunit : e.unitWidth q ∈ Set.Icc (0:ℝ) L := by
    unfold unitWidth
    split
    · have hw := (h.wage_pos hL).le
      have hp := mul_nonneg h.portion.1 hw
      exact ⟨div_nonneg hp hq.boost_pos.le, (div_le_self hp hq.boost_one).trans
        ((mul_le_of_le_one_left hw h.portion.2).trans h.wage.2)⟩
    · exact h.pad
  exact ⟨mul_nonneg h.nonneg hunit.1, mul_le_mul_of_nonneg_left hunit.2 h.nonneg⟩

lemma focus_width (hq : Big b q) (hr : e.run = true) (h1 : e.portion = 1)
    {K : ℝ} {k : P.Kit b} (hk : k.Fits q L K) :
    100 * e.dose / K ≤ e.width q := by
  have hu : 0 < L := zero_lt_one.trans_le hL
  have hk' := zero_lt_one.trans_le hk.one
  rw [mul_comm, mul_div_assoc, width, unitWidth, ite_eq_left hr, h1, one_mul]
  refine mul_le_mul_of_nonneg_left (le_trans ?_
    (div_le_div_of_nonneg_right h.wage.1 hq.boost_pos.le)) h.nonneg
  rw [div_le_div_iff₀ hk' hq.boost_pos, ← mul_le_mul_iff_right₀ hu, mul_comm L,
    ← mul_assoc L, mul_inv_cancel₀ hu.ne', one_mul]
  exact hk.boost

variable {k : P.Kit b} {p : Nat.Primes} {D : ℕ} {hue : P.Hues} {K s u B' : ℝ}

local notation "c" => boost b (zoom p D)

lemma plausible (hq : Big b (zoom p D)) (hg : P.Good p)
    (hk : k.Fits (zoom p D) L K)
    (hu : 0 < u) (hB : 1 ≤ B) (hb : K * B ≤ B')
    (hf : Engine.Hues.Faint (Rates.pot s 0.005) hue) :
    (e.control p D k hue u).Plausible p K B' s u e.run := by
  have hB0 := zero_lt_one.trans_le hB
  have hBB' := (le_mul_of_one_le_left hB0.le hk.one).trans hb
  have hb0 := hB0.trans_le hBB'
  have hw := h.wage_pos hL
  have hl := zero_lt_one.trans_le hL
  have hK := zero_lt_one.trans_le hk.one
  have hc := hq.boost_pos
  have bw : c * L ≤ K :=
    le_trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hc.le (by norm_num)) hl.le)
      hk.boost
  have wl : e.wage ≤ K :=
    h.wage.2.trans ((le_mul_of_one_le_left hl.le hq.boost_one).trans bw)

  have lower : K⁻¹ ≤ c / e.wage := by
    rw [← one_div]
    gcongr; exact hq.boost_one
  have upper : c / e.wage ≤ K := by
    rw [div_eq_mul_inv]
    exact le_trans (mul_le_mul_of_nonneg_left ((inv_le_comm₀ hw hl).mpr h.wage.1) hc.le) bw
  constructor
  · calc
      _ ≤ u / (K * B) := by gcongr
      _ = K⁻¹ * (u * B⁻¹) := by rw [div_eq_mul_inv, mul_inv]; ring
      _ ≤ _ := mul_le_mul lower (mul_le_mul_of_nonneg_left h.tax.1 hu.le)
        (by positivity) (by positivity)
  · have : 0 ≤ e.tax := (inv_nonneg.mpr hB0.le).trans h.tax.1
    calc
      _ ≤ K * (u * B) := mul_le_mul upper (mul_le_mul_of_nonneg_left h.tax.2 hu.le)
        (by positivity) hK.le
      _ ≤ _ := by rw [mul_left_comm]; gcongr
  · exact ⟨mul_nonneg hu.le h.limit.1, mul_le_mul_of_nonneg_left
      (h.limit.2.trans hBB') hu.le⟩
  · exact fun hp => ⟨by simp [control, h.unary hp], hg.rank hp⟩
  · exact ⟨S.extraExp, (zpow_natCast ..).symm, by simpa using hk.shear⟩
  · exact hf
  · exact hk.rise
  · exact hg.cover
  · exact hk.stop
  · exact fun _ w i v j => (Nat.cast_le.mpr (P.tape_bound e.aim w i v j)).trans hk.dim

end Valid
end Slice
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Marks.Pan
