module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Hermite.Form
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.WGauss
public import OAI.NumberTheory.Langlands.Tilt.EpsPow
import OAI.NumberTheory.Langlands.Xi
import OAI.NumberTheory.Langlands.WittVector.Unit
import OAI.NumberTheory.Langlands.BallField

/-!
# Cyclotomic progression in Ainf

We place the knots for Hermite interpolation, and bound the determinant
cost. For the latter we must show a Gauss valuation of [ε]−1 is at
most logarithmic in the radius. The argument here employs no FF rings
or logarithms: express this as ([ε^(1/p^k)]−1) times a geometric
sum. The first factor can be tested on digit zero; the second, mapping
to p^k after passage to Witt vectors of the residue field, on digit k.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Hermite

open ArithmeticGeometry.Langlands Langlands

open Langlands.Ainf WGauss

variable (p : ℕ) [Fact p.Prime]

def cp : ℝ := p / ((p : ℝ) - 1)

lemma cp_bounds : 1 ≤ cp p ∧ cp p ≤ 2 := by
  have hp : 2 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  rw [cp, le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)]
  constructor <;> linarith

def root (n : ℕ) : Ball p ≃+* Ball p :=
  (iterateFrobeniusEquiv _ p n).symm

lemma root_pow (n) (x : Ball p) : (root p n x) ^ (p ^ n) = x :=
  (iterateFrobeniusEquiv _ p n).apply_symm_apply x

variable {p}

omit [Fact p.Prime] in
private lemma pRad_root {d : ℝ} {n : ℕ} (hn : 0 < n) :
    pRad p (d / n) ^ n = pRad p d := by
  rw [pRad, pRad, ← Real.rpow_mul_natCast (Nat.cast_nonneg p), neg_mul,
    div_mul_cancel₀ _ (by positivity)]

lemma deep_root {x : Ball p} {d : ℝ} {n : ℕ} (hn : 0 < n)
    (h : Deep p (x ^ n) d) : Deep p x (d / n) := by
  rw [Deep, ← pRad_root hn, norm_pow_eq] at h
  exact le_of_pow_le_pow_left₀ hn.ne' (pRad_nonneg ..) h

lemma depth_root {x : Ball p} {d : ℝ} {n : ℕ} (hn : 0 < n)
    (h : Depth p (x ^ n) d) : Depth p x (d / n) := by
  rw [Depth, ← pRad_root hn, norm_pow_eq] at h
  exact (pow_left_inj₀ (norm_nonneg _) (pRad_nonneg ..) hn.ne').mp h

variable (p)

def epsilon (m : ℕ) : Ball p := root p m (Tilt.eps p)
def q (m : ℕ) : AinfC p := teich p (epsilon p m)
def Z : AinfC p := teich p (Tilt.eps p) - 1

lemma epsilon_pow (m) : epsilon p m ^ (p ^ m) = Tilt.eps p := root_pow p m _

lemma epsilon_depth (m) : Depth p (epsilon p m - 1) (cp p / p ^ m) := by
  rw [← Nat.cast_pow]
  apply depth_root (pow_pos (Fact.out : p.Prime).pos _)
  rw [sub_pow_char_pow, epsilon_pow, one_pow]
  exact Tilt.depth_eps_sub_one p

lemma q_pow (m) : q p m ^ (p ^ m) - 1 = Z p := by
  rw [q, ← map_pow, epsilon_pow, Z]

lemma red_q (m) : red (q p m) = epsilon p m := red_teich _

lemma epsilon_unit (m) : IsUnit (epsilon p m) :=
  (unitBall.isUnit_iff.mpr (Tilt.norm_eps p)).map (root p m)

lemma epsilon_inj (m) : Function.Injective (epsilon p m ^ · : ℕ → Ball p) := by
  intro i j he
  dsimp only [epsilon] at he
  rw [← map_pow, ← map_pow, (root p m).injective.eq_iff] at he
  replace he := congrArg Subtype.val he
  change (Tilt.eps p).val ^ _ = (Tilt.eps p).val ^ _ at he
  rw [← Tilt.epsPow_natCast, ← Tilt.epsPow_natCast, (Tilt.injective_epsPow p).eq_iff] at he
  exact_mod_cast he

lemma q_unit (m) : IsUnit (q p m) := (epsilon_unit p m).map (teich p)

private lemma epsilon_res (m) : unitBall.residue _ (epsilon p m) = 1 := by
  rw [← sub_eq_zero, ← map_one (unitBall.residue _), ← map_sub, unitBall.residue_eq_zero,
      (epsilon_depth p m).norm_eq, ← pRad_zero p]
  exact pRad_strictAnti p (div_pos (zero_lt_one.trans_le (cp_bounds p).1)
    (pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _))

private lemma q_dvd (m) {i j : ℕ} (hi : i ≤ p ^ m) (hj : j < i) :
    q p m ^ i - q p m ^ j ∣ Z p := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨a, rfl, ha⟩ : ∃ a, i = j + a ∧ 0 < a := ⟨i - j, by omega, by omega⟩
  obtain ⟨k, v, hv, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd ha.ne' p hp.ne_one
  have hkm : k ≤ m := by
    have := Nat.le_of_dvd ha (dvd_mul_right (p ^ k) v)
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp (by omega)
  have hunit : IsUnit (∑ r ∈ Finset.range v, (q p m ^ (p ^ k)) ^ r) := by
    rw [WittVector.isUnit_iff_coeff_zero, unitBall.isUnit_iff]
    have ball (a : Ball p) : ‖a‖ ≤ 1 := a.property
    apply le_antisymm (ball _)
    rw [← not_lt, ← unitBall.residue_eq_zero]
    change unitBall.residue _ (red _) ≠ _
    simp only [map_sum, map_pow, red_q, epsilon_res, one_pow,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact (CharP.cast_eq_zero_iff _ p _).not.mpr hv
  rw [pow_add, ← mul_sub_one, pow_mul, ← geom_sum_mul]
  refine ((q_unit p m).pow j).dvd_mul_left.mp (mul_dvd_mul_left _ ?_)
  refine hunit.dvd_mul_left.mp (mul_dvd_mul_left _ ?_)
  rw [← q_pow p m]
  exact dvd_pow_sub_one_of_dvd (pow_dvd_pow _ hkm)

lemma geo {m l} (h : l ≤ p ^ m) : Geo (q p m) (Z p) l where
  nz := by
    intro he
    replace he := congrArg red he
    rw [Z, map_sub, map_one, map_zero, red_teich] at he
    exact (Tilt.depth_eps_sub_one p).ne_zero he
  unit := q_unit p m
  inj := by
    intro i j he
    exact epsilon_inj p m (by simpa only [map_pow, red_q] using congrArg red he)
  dvd := by
    intro i j hi hj ne
    rcases lt_or_gt_of_ne ne with hl|hl
    · rw [← neg_sub, neg_dvd]
      exact q_dvd p m (hj.trans h) hl
    · exact q_dvd p m (hi.trans h) hl

lemma low_Z (n : ℕ) : Low ((p : ℝ) ^ n) (Z p) (n + 2) := by
  let s := (p : ℝ) ^ n
  have hs : 0 < s := pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _
  let G := ∑ i ∈ Finset.range (p ^ n), q p n ^ i
  have hr : WittVector.map (unitBall.residue _) G = (p : WittVector p _) ^ n := by
    simp [G, q, teich, epsilon_res]
  have hc : unitBall.residue _ (G.coeff n) = 1 := by
    rw [← WittVector.map_coeff, hr, WittVector.coeff_p_pow]
  have hG : Low s G n := by
    refine (low_iff_digit hs).mpr ⟨n, ?_⟩
    rw [sub_self, zero_div, shallow_zero_iff]
    change 1 ≤ ‖G.digit n‖
    rw [← not_lt, ← unitBall.residue_eq_zero]
    intro he
    rw [← WittVector.digit_pow, map_pow, he, zero_pow (pow_pos (Fact.out : p.Prime).pos _).ne']
      at hc
    exact zero_ne_one hc
  rw [← q_pow p n, ← geom_sum_mul]
  refine hG.mul ?_ hs
  have h : Shallow p (red (q p n - 1)) (cp p / s) := by
    rw [map_sub, red_q, map_one]
    exact (epsilon_depth p n).shallow
  exact (low_red hs h).mono (by rw [mul_div_cancel₀ _ hs.ne']; exact (cp_bounds p).2)

/-- Explicit loss in the Gauss estimate. -/
def loss (d n : ℕ) : ℝ := d * (d.factorial + 2 * d * (n + 2 : ℝ))

lemma low_cost (d n : ℕ) {s : ℝ} (hs : 0 < s) (hn : s ≤ (p : ℝ) ^ n) :
    Low s (cost d (Z p)) (loss d n) := by
  rw [cost, loss, ← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul]
  exact low_pow hs ((low_nat hs (Nat.factorial_pos d)).mul (low_pow hs
    ((low_Z p n).down hs hn) _) hs) _

open Langlands.Tilt
variable {p}

/-- The contact formula for powers of ε. -/
lemma contact (u v : ℤ_[p]) (k : ℕ)
    (hu : (p : ℤ_[p]) ^ k ∣ u - v) :
    Deep p (epsPow p u - epsPow p v) (p ^ k * cp p) ∧
      (¬ (p : ℤ_[p]) ^ (k + 1) ∣ u - v →
        Shallow p (epsPow p u - epsPow p v) (p ^ k * cp p)) := by
  have mono (a b : ℤ_[p]) :
      ‖epsPow p (a * b) - 1‖ ≤ ‖epsPow p a - 1‖ := by
    refine PadicInt.denseRange_natCast.induction_on b
      (isClosed_le (by fun_prop) continuous_const) (fun n => ?_)
    rw [epsPow_mul_natCast]
    induction n with
    | zero => simp
    | succ n ih =>
      let x := epsPow p a
      rw [pow_succ, show x ^ n * x - 1 = (x ^ n - 1) * x + (x - 1) by ring]
      apply (IsUltrametricDist.norm_add_le_max ..).trans
      rw [norm_mul, norm_epsPow, mul_one]
      exact max_le ih le_rfl
  obtain ⟨a, ha⟩ := hu
  have eq : ‖epsPow p u - epsPow p v‖ = ‖(epsPow p a - 1) ^ p ^ k‖ := by
    rw [sub_eq_iff_eq_add.mp ha, epsPow_add, ← sub_one_mul, norm_mul, norm_epsPow, mul_one,
      mul_comm _ a, ← Nat.cast_pow, epsPow_mul_natCast, sub_pow_char_pow, one_pow]
  rw [Deep, Shallow, eq, ← Nat.cast_pow]
  have hε : Depth p (epsPow p 1 - 1) (cp p) := by
    rw [epsPow_one]
    exact depth_eps_sub_one p
  constructor
  · exact (hε.deep.of_norm_le (by simpa using mono 1 a)).pow _
  · intro ne
    have ha' : IsUnit a := by
      by_contra h
      rw [PadicInt.not_isUnit_iff, PadicInt.norm_lt_one_iff_dvd] at h
      apply ne
      rw [pow_succ, ha]
      exact mul_dvd_mul_left _ h
    obtain ⟨b, hb⟩ := ha'.exists_right_inv
    exact (hε.shallow.of_norm_le (by simpa only [hb] using mono a b)).pow _

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Hermite
