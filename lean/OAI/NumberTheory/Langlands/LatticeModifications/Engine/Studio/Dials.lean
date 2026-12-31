module

public import OAI.NumberTheory.Langlands.LatticeModifications.Engine.Studio
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Dials and their perturbation stratum

The temperature increment on an insertion edge decays exponentially
with level, before modulation by lever and pitch. Normal-comparison
gaps are priced with a buffer to make room for propagation precision.
The same formula applies in unary jobs (there the normal coordinate
doesn't actually affect temperature or price).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Engine

open Real MeterTree Rates

variable {g : Bounds} {pair run : Bool} {ι : Type} [Fintype ι] [DecidableEq ι] {u : ℝ}
namespace Studio

variable (S : Studio g pair run ι u)
local notation "T" => g.tree pair run

def breeze (n : ℕ) := exp (-S.z.root) * g.q⁻¹ ^ n

def amp (n : ℕ) := S.v.T * S.breeze n * S.v.lever.rise n

def margin := buffer g.b g.q (S.v.lever.rise 0) * S.v.T

def rate := S.v.G + S.margin / 2

def base : (T).Dial := (
  fun e => S.amp e.path.length * (S.v.gear e.lane).pitch e.path e.slot,
  fun x => S.rate * S.breeze ((T).level x))

def tint : (T).Dial := narrow S.base 1

/-- In a stratum we keep both types of boards in their chambers. -/
structure Flame (L : ℕ) (t : ℝ) (D : (T).Dial) : Prop where
  le : L ≤ (T).N
  scale : t ∈ Set.Icc 1 (cap g.s ^ 2)
  edge (n) (hn : n < L) : ∃ r, |r-t| ≤ (cap g.s)⁻¹ ∧
    ∀ e : (T).Edge, e.path.length = n → D.1 e = r * S.base.1 e
  normal : ∃ r, |r-t| ≤ (cap g.s)⁻¹ ∧ ∀ x, D.2 x = r * S.base.2 x

lemma flame {t} (ht : t ∈ Set.Icc 1 (cap g.s^2)) :
    S.Flame (T).N t (t • S.base) :=
  ⟨le_rfl, ht, fun _ _ => ⟨t, by rw [sub_self, abs_zero]; positivity, fun _ _ => rfl⟩,
    t, by rw [sub_self, abs_zero]; positivity, fun _ => rfl⟩

private lemma one_scale : (1:ℝ) ∈ Set.Icc 1 (cap g.s ^ 2) :=
  ⟨le_rfl, by growth [g.slack]⟩

lemma flame_base : S.Flame (T).N 1 S.base := by simpa using S.flame one_scale

lemma tint_edge (e : (T).Edge) :
    S.tint.1 e = if e.path.length < 1 then S.base.1 e else 0 := rfl

lemma flame_test {D : (T).Dial} (h : D = S.base ∨ D = S.tint ∨ D = 0)
    {a : ℝ} (ha : |a| ≤ (cap g.s)⁻¹) :
    S.Flame (T).N 1 (S.base + a • D) := by
  have h' : |1+a-1| ≤ (cap g.s)⁻¹ := by simpa using ha
  rcases h with rfl | rfl | rfl
  · exact ⟨le_rfl, one_scale, fun _ _ => ⟨_, h', fun _ _ => by simp [add_mul]⟩,
      _, h', fun _ => by simp [add_mul]⟩
  · refine ⟨le_rfl, one_scale, ?_, _, h', fun _ => by simp [tint, narrow, add_mul]⟩
    intro n _
    by_cases hn : n < 1
    · exact ⟨_, h', fun e he => by
        change _ + a * S.tint.1 e = _
        rw [tint_edge, he, ite_eq_left hn, add_mul, one_mul]⟩
    · exact ⟨1, by rw [sub_self, abs_zero]; positivity,
        fun e he => by
          change _ + a * S.tint.1 e = _
          rw [tint_edge, he, ite_eq_right hn, mul_zero, add_zero, one_mul]⟩
  · simpa using S.flame_base

lemma flame_tip (l : S.z.lit = true) :
    S.Flame 1 (cap g.s^2) ((cap g.s^2) • S.tint) := by
  have h : |cap g.s^2 - cap g.s^2| ≤ (cap g.s)⁻¹ := by rw [sub_self, abs_zero]; positivity
  exact ⟨g.tree_one pair run (S.z.lit_ok l).2.1, ⟨one_scale.2, le_rfl⟩,
    fun _ hn => ⟨_, h, fun e he => by
      change _ * S.tint.1 e = _
      rw [tint_edge, he, ite_eq_left hn]⟩, _, h, fun _ => rfl⟩

def reserve (t : ℝ) : Reserve where
  cap n := 10*(2*g.b+1)*t*S.amp n
  defect n := t*S.amp n / 10

lemma breeze_pos (n) : 0 < S.breeze n := by
  have : 0 < g.q := zero_lt_one.trans g.q_large
  unfold breeze; positivity

lemma rise (n) : 1 ≤ S.v.lever.rise n ∧ S.v.lever.rise n ≤ g.K :=
  ⟨S.v.lever.one n, (S.v.lever.anti (Nat.zero_le _)).trans S.hv.rise⟩

lemma amp_pos (n) : 0 < S.amp n :=
  mul_pos (mul_pos S.T_pos (S.breeze_pos n)) (zero_lt_one.trans_le (S.rise _).1)

positivity_by breeze _ _ using breeze_pos
positivity_by amp _ _ using amp_pos

lemma breeze_anti : Antitone S.breeze :=
  fun _ _ h => mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (inv_nonneg_of_nonneg (zoom_pos ..).le)
      (inv_le_one_of_one_le₀ g.q_large.le) h) (exp_pos _).le

lemma breeze_le (n) : S.breeze n ≤ 1 := by
  refine (S.breeze_anti n.zero_le).trans ?_
  simpa [breeze] using S.z.inRange.1

lemma breeze_succ (n) : S.breeze (n+1) * g.q = S.breeze n := by
  rw [breeze, pow_succ, ←mul_assoc, mul_assoc (_ * _) _ g.q,
    inv_mul_cancel₀ (zoom_pos ..).ne', mul_one]
  rfl

lemma amp_anti : Antitone S.amp := by
  intro i j h
  exact mul_le_mul (mul_le_mul_of_nonneg_left (S.breeze_anti h) S.T_pos.le)
    (S.v.lever.anti h) (zero_le_one.trans (S.rise _).1)
    (mul_nonneg S.T_pos.le (by positivity))

lemma amp_succ (n) : S.amp (n+1)*g.q ≤ S.amp n := by
  rw [amp, mul_right_comm _ _ g.q, mul_assoc _ _ g.q, S.breeze_succ]
  exact mul_le_mul_of_nonneg_left (S.v.lever.anti (Nat.le_succ n))
    (mul_nonneg S.T_pos.le (by positivity))

lemma funds :
    0 < u ∧ u/g.B ≤ S.v.T ∧ S.v.T ≤ u*g.B ∧ 0 ≤ S.v.G ∧ S.v.G ≤ u*g.B :=
  ⟨S.hu, S.hv.pos, S.hv.top, S.hv.range⟩

lemma margins : S.v.T ≤ S.margin ∧ S.margin ≤ g.W^4 * S.v.T / 10 := by
  unfold margin buffer
  constructor <;> growth [g.slack, g.coins, S.T_pos, S.rise 0]

lemma margin_pos : 0 < S.margin := S.T_pos.trans_le S.margins.1

lemma control_margin (t : ℝ) : S.v.margin g.q t = t * S.margin := by
  rw [Control.margin, margin]
  ring

lemma rate_pos : 0 < S.rate := add_pos_of_nonneg_of_pos S.hv.range.1
  (div_pos S.margin_pos (by norm_num))

lemma buffer_need {t : ℝ} (ht : 0 ≤ t) (x : (T).Pool) :
    need (S.reserve t) x ≤ (t * (S.margin / 4)) * S.breeze ((T).level x) := by
  have d (n) : (S.reserve t).cap n ≤ (t*(S.margin/4)) * S.breeze (n+1) := by
    dsimp only [reserve, amp, margin, buffer]
    rw [← S.breeze_succ n]
    calc
      _ ≤ 25 * (2*g.b+1)*t *
          (S.v.T * (S.breeze (n+1)*g.q) * S.v.lever.rise 0) := by
        have := S.T_pos
        have := zero_le_one.trans (S.rise n).1
        have q : 0 < g.q := zoom_pos ..
        gcongr
        · norm_num
        · exact S.v.lever.anti (Nat.zero_le _)
      _ = _ := by ring
  cases x
  · exact (d 0).trans (mul_le_mul_of_nonneg_left (S.breeze_anti (show 0 ≤ 0+1 by decide))
      (mul_nonneg ht (div_nonneg S.margin_pos.le (by norm_num))))
  · exact d _

variable {S} {L : ℕ} {t : ℝ} {D : (g.tree pair run).Dial}
namespace Flame

variable (h : S.Flame L t D)
include h

lemma pos : 0 < t := zero_lt_one.trans_le h.scale.1

lemma rate_band {r} (hr : |r-t| ≤ (cap g.s)⁻¹) : t/2 ≤ r ∧ r ≤ 2*t := by
  have := abs_le.mp hr
  have : (cap g.s)⁻¹ ≤ 1/2 := by growth [g.slack]
  constructor <;> linarith [h.scale.1]

private lemma later (n) :
    (S.reserve t).cap (n+1) ≤ t * S.amp n / 10 := by
  dsimp only [reserve]
  rw [le_div_iff₀ (by norm_num)]
  calc
    _ = t * (S.amp (n+1) * (100 * (2*g.b+1))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left g.wide' (by positivity)).trans (S.amp_succ n)) h.pos.le

private lemma gap {n} {r} (hr : |r-t| ≤ (cap g.s)⁻¹) :
    (S.reserve t).defect n + (S.reserve t).cap (n+1) ≤ r * S.amp n := by
  apply le_trans (add_le_add le_rfl (h.later n))
  dsimp only [reserve]
  have : t/5 ≤ r := by linarith [h.rate_band hr, h.pos]
  apply le_trans _ (mul_le_mul_of_nonneg_right this (by positivity))
  exact le_of_eq (by ring)

private lemma high (e : (T).Edge) (he : e.path.length < L) :
    D.1 e + (S.reserve t).cap (e.path.length+1) ≤ (S.reserve t).cap e.path.length := by
  obtain ⟨r, hr, s⟩ := h.edge _ he
  rw [s _ rfl]
  apply le_trans (add_le_add le_rfl (h.later _))
  dsimp only [base, reserve]
  have ht := h.pos
  have one := (S.v.gear e.lane).one_pitch e.path e.slot
  let a := S.amp e.path.length
  calc
    _ ≤ (2*t)*(a * (2*(2*g.b:ℝ))) + t*a/10 := by
      have := zero_le_one.trans one
      gcongr
      · exact (h.rate_band hr).2
      · exact (S.v.gear _).pitch_bound _ _
    _ = (4*(2*g.b:ℝ)+1/10)*t*a := by ring
    _ ≤ _ := by
      unfold a
      gcongr
      linarith

lemma fits : Fits D (S.reserve t) L := by
  have := h.pos
  refine ⟨h.le, ?_, ?_, ?_, ?_, h.high, ?_⟩
  · intros; dsimp only [reserve]; positivity
  · intros; dsimp only [reserve]; positivity
  · intro e he
    obtain ⟨r, hr, s⟩ := h.edge _ he
    rw [s _ rfl]
    dsimp only [base]
    rw [← mul_assoc]
    have rp : 0 ≤ r := by linarith [(h.rate_band hr).1]
    exact (h.gap hr).trans (le_mul_of_one_le_right (by positivity) ((S.v.gear _).one_pitch ..))
  · intro e he j hj
    obtain ⟨r, hr, s⟩ := h.edge _ he
    rw [s e rfl, s {e with slot := j} rfl]
    apply le_trans (add_le_add (h.gap hr) le_rfl)
    dsimp only [base]
    rw [←mul_add, ←mul_one_add]
    have rp : 0 ≤ r := by linarith [(h.rate_band hr).1]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((S.v.gear _).pitch_lt e.path hj) (by positivity)) rp
  · intro x
    obtain ⟨r, hr, s⟩ := h.normal
    rw [s, s]
    dsimp only [base]
    have rp : 0 ≤ r := by linarith [(h.rate_band hr).1]
    have := S.rate_pos
    refine ⟨by positivity, mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (S.breeze_anti (Nat.zero_le _)) this.le) rp⟩

private lemma price_error {r} (hr : |r-t| ≤ (cap g.s)⁻¹) :
    |r * S.rate - t*S.rate| ≤ t * S.margin / 4 := by
  rw [← sub_mul, abs_mul, abs_of_pos S.rate_pos]
  refine le_trans (mul_le_mul_of_nonneg_right hr S.rate_pos.le) ?_
  unfold Studio.rate
  growth [S.funds, S.margins, g.slack, h.scale.1]

lemma buffer (x : (T).Pool) :
    need (S.reserve t) x + t * S.v.G * S.breeze ((T).level x) ≤ D.2 x ∧
    D.2 x + need (S.reserve t) x ≤ t*(S.v.G + S.margin) * S.breeze ((T).level x) := by
  obtain ⟨r, hr, s⟩ := h.normal
  rw [s]
  dsimp only [base]
  rw [← mul_assoc]
  have er := abs_le.mp (h.price_error hr)
  unfold Studio.rate at er ⊢
  have en := S.buffer_need h.pos.le x
  constructor
  · apply le_trans (add_le_add en le_rfl)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [er]) (by positivity)
  · apply le_trans (add_le_add le_rfl en)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [er]) (by positivity)

lemma max_fee :
    2*D.2 none + (S.reserve t).cap 0 ≤ t*(2 * S.v.G + 2 * S.margin) := by
  have hn : D.2 none + (S.reserve t).cap 0 ≤ t*(S.v.G + S.margin) :=
    (h.buffer none).2.trans (mul_le_of_le_one_right
      (mul_nonneg h.pos.le (add_nonneg S.hv.range.1 S.margin_pos.le)) (S.breeze_le _))
  linarith only [hn, h.fits.pos _ (Nat.zero_le L)]

lemma allowed : Allowed (depth g.s u) D (S.reserve t) L := by
  refine ⟨h.fits, ?_, ?_⟩
  · apply le_trans (add_le_add (le_mul_of_one_le_left (h.fits.normal none).1
      (by norm_num : (1:ℝ)≤2)) le_rfl)
    apply le_trans h.max_fee
    unfold depth
    growth [S.funds, S.margins, g.slack, h.scale.1, h.scale.2, g.heat]
  · intro k _
    exact mul_le_mul_of_nonneg_left (S.amp_anti (Nat.zero_le k))
      (mul_nonneg (by positivity) h.pos.le)

end Flame

variable (S)

lemma base_bounds (i) : temp S.base i ∈ Set.Icc 0 (cap g.s * u) := by
  obtain ⟨p, b⟩ := S.flame_base.fits.temp_bounds i (level_le _)
  refine ⟨p, b.trans (S.flame_base.max_fee.trans ?_)⟩
  growth [S.funds, S.margins, g.slack]

lemma tint_bounds (i) : temp S.tint i ∈ Set.Icc 0 (cap g.s * u) := by
  obtain ⟨p, b⟩ := narrow_temp_bounds S.flame_base.fits.warm 1 i (level_le _)
  exact ⟨p, b.trans (S.base_bounds i).2⟩

lemma tint_small (l : S.z.lit = true) (i) : temp S.tint i ≤ g.W^4 * S.v.T := by
  apply le_trans (narrow_temp_bounds S.flame_base.fits.warm 1 i (level_le _)).2
  apply le_trans (S.flame_base.fits.temp_bounds i (level_le _)).2
  apply le_trans S.flame_base.max_fee
  rw [(S.hv.unary (S.z.lit_ok l).1).1]
  linarith only [S.margins.2, S.margin_pos]

end Studio
end OAI.NumberTheory.Langlands.LatticeModifications.Engine

