module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.PeriodStreak
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.MasterBounds
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Hermite.Sweep

/-!
# Hermite interpolation: assembly to StreakAPI

This plugs the finite sweeps, uniformly for all radii, into
the gates for period transfer.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

namespace Hermite

open ArithmeticGeometry.Langlands

open Filter Tilt WGauss Run.Stripe

variable (r : Run)

abbrev J := Jump.herm r

/-- Baseline energies. -/
def src (i : ℕ) := (r.dial i).energy ((J r).src i)
def tgt (i : ℕ) := (r.dial i).energy ((J r).tgt i)

abbrev B (i) := (r.dial i).s

def power (i) := r.t i ^ 4

lemma bp (i) : 0 < B r i := (r.dial_positive i).s_pos

lemma np (i) : 0 < (r.n i : ℝ) := Nat.cast_pos.mpr (r.c.n_pos (r.t_pos i))

lemma sp (i) : 0 < src r i := (r.dial i).energy_pos ((J r).src_pos i)

lemma tp (i) : 0 < tgt r i := (r.dial i).energy_pos ((J r).tgt_pos i)

lemma rb (v : r.Radius) : (0 : ℝ) < v := zero_lt_one.trans_le v.property.1

lemma energy_bound (i) : src r i ≤ r.energy .first i ∧ src r i ≤ 1 := by
  have hm : r.win .first i ≤ (J r).src i := (J r).src_pos i
  have hf : r.energy .first i ≤ 1 :=
    inv_le_one_of_one_le₀ (by
      exact_mod_cast Nat.mul_pos (r.win_pos _ _) (r.dial i).Z_pos)
  have hs : src r i ≤ r.energy .first i := by
    unfold src Run.energy Dial.energy
    have := r.win_pos .first i
    have := (r.dial i).Z_pos
    gcongr
  exact ⟨hs, hs.trans hf⟩

lemma fuel_narrow (k : ℕ → ℕ) (hk : ∀ i, 0 < k i) (W) (i) :
    r.fuel W (narrower W k hk) i = (r.dial i).energy (k i) := by
  change ((W i : ℝ) / k i) / _ = _
  rw [div_div, mul_left_comm, ← div_div, div_self (W i).2.ne', Dial.energy, Nat.cast_mul,
    one_div]

lemma ratio (i) :
    tgt r i = src r i * ((1 / r.P.ram) / r.P.Q) / (B r i : ℝ) ^ 5 := by
  have hc : (J r).count i = r.P.ram * (B r i) ^ 5 * r.P.Q := by
    change _ * r.P.Q ^ 1 = _
    rw [pow_one]
    rfl
  unfold tgt src Dial.energy
  rw [(J r).tgt_eq, hc]
  push_cast
  simp only [mul_inv_rev, div_eq_mul_inv, one_mul]
  ring

lemma rone : (1 : ℝ) / r.P.ram ≤ 1 := by
  rw [one_div]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast r.P.ram_pos)

lemma qgt : (1 : ℝ) < r.P.Q := by exact_mod_cast one_lt_resCard _

lemma scale_le (i) (v : r.Radius) :
    (B r i : ℝ) ^ 2 / (v * src r i) ≤ r.n i / tgt r i := by
  rw [div_le_div_iff₀ (mul_pos (rb r v) (sp r i)) (tp r i), ratio,
    ← mul_div_assoc, div_le_iff₀ (pow_pos (Nat.cast_pos.mpr (bp r i)) _)]
  calc
    _ ≤ (B r i : ℝ) ^ 5 * (src r i * 1) := by
      gcongr
      · apply mul_nonneg (sp r i).le
        positivity
      · exact_mod_cast bp r i
      · norm_num
      · exact (sp r i).le
      · exact (div_le_one (zero_lt_one.trans (qgt r))).mpr ((rone r).trans (qgt r).le)
    _ ≤ _ := by
      rw [mul_one, mul_comm]
      gcongr
      exact (le_mul_of_one_le_left (sp r i).le v.property.1).trans
        (le_mul_of_one_le_left (mul_pos (rb r v) (sp r i)).le
          (by exact_mod_cast r.c.n_pos (r.t_pos i)))

set_option exponentiation.threshold 1000 in
lemma huge (a : ℕ) : ∀ᶠ i in UFrame.omega.f, a ≤ B r i := by
  filter_upwards [r.huge a] with i hi
  rw [B, r.s_eq]
  exact hi.trans (Nat.le_self_pow (by decide) _)

set_option exponentiation.threshold 1000 in
lemma tall : ∀ᶠ i in UFrame.omega.f, r.n i ≤ B r i := by
  filter_upwards [r.height_sandwich false] with i hi
  rw [B, r.s_eq]
  exact hi.2.trans (Nat.pow_le_pow_right (r.t_pos i) (by decide))

lemma cap :
    ∀ᶠ i in UFrame.omega.f, r.n i / tgt r i ≤ (r.P.p : ℝ) ^ (power r i) := by
  filter_upwards [r.height_cap false] with i hi
  have ht : (J r).tgt i ≤ (r.dial i).cap :=
    (show (J r).tgt i ≤ (J r).tgt i * (r.dial i).Z from
      Nat.le_mul_of_pos_right _ (r.dial i).Z_pos).trans
      (r.dial_positive i).win_second_le
  rw [tgt, Dial.energy, div_inv_eq_mul]
  exact_mod_cast (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ht)).trans hi

abbrev slots := r.C.m + 1

lemma latency_le (d n : ℕ) : latency d n ≤ latency d 0 * ((n : ℝ) + 1) := by
  unfold latency loss
  rw [mul_assoc ((d - 1 : ℕ) : ℝ)]
  simp only [Nat.cast_zero, zero_add]
  gcongr
  rw [add_mul, mul_assoc (d : ℝ), add_mul, mul_assoc (2*_)]
  gcongr
  · exact le_mul_of_one_le_right (by positivity) (by simp)
  · linarith [Nat.cast_nonneg (α := ℝ) n]
  · simp

lemma shallow {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in UFrame.omega.f, latency (slots r) (power r i) ≤ ε * r.n i := by
  filter_upwards [r.height_shallow false (latency (slots r) 0)
    (by unfold latency loss; positivity) he] with i hi
  apply (latency_le ..).trans
  rw [power, Nat.cast_pow]
  exact hi

lemma sized :
    ∀ᶠ i in UFrame.omega.f, ∀ v : r.Radius,
      Sized r.P.p (B r i) (r.n i) (slots r) (power r i) (v * src r i) := by
  filter_upwards [huge r 16, huge r r.P.p, tall r, shallow r (half_pos zero_lt_one), cap r]
    with i big hp tall early cap v
  exact ⟨big, r.c.n_pos (r.t_pos i), tall,
    early.trans_lt (mul_lt_of_lt_one_left (np r i) (by norm_num)), mul_pos (rb r v) (sp r i),
    (mul_le_of_le_one_right (rb r v).le (energy_bound r i).2).trans
      (v.property.2.trans (Nat.cast_le.mpr hp)), (scale_le r i v).trans cap⟩

lemma scale_ge :
    ∀ᶠ i in UFrame.omega.f, ∀ v : r.Radius,
      r.n i / src r i ≤ (B r i : ℝ) ^ 2 / (v * src r i) := by
  filter_upwards [huge r r.P.p, tall r] with i hi ht v
  rw [← div_div, div_le_div_iff_of_pos_right (sp r i), le_div_iff₀ (rb r v), sq]
  exact mul_le_mul (Nat.cast_le.mpr ht) (v.property.2.trans (Nat.cast_le.mpr hi))
    (rb r v).le (by positivity)

lemma gap (K : ℕ) :
    ∀ᶠ i in UFrame.omega.f, levels (B r i) + 2 + K ≤ (r.dial i).depth := by
  filter_upwards [huge r 16, huge r (K + 2)] with i hi hk
  have ht := hk.trans (Nat.le_self_pow (by decide : 4 ≠ 0) _)
  have := levels_gap hi
  change _ ≤ B r i ^ 5 - B r i ^ 4
  omega

lemma fades {ε : ℝ} (he : 0 < ε) : ∀ᶠ i in UFrame.omega.f, 11 / (B r i : ℝ) ≤ ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (11 / ε)
  filter_upwards [huge r N] with i hi
  exact (div_le_iff₀ (Nat.cast_pos.mpr (bp r i))).mpr
    ((div_le_iff₀' he).mp (hN.le.trans (Nat.cast_le.mpr hi)))

variable {r} (p : Portal r)

abbrev u (z) (i) (x : p.Ends i) :=
  rep (Tilt.kummer z (r.P.base.galMap (p.st i x))) (r.n i)

lemma sweeps {z} (ha : p.Aligns z) :
    ∀ᶠ i in UFrame.omega.f, ∀ v : r.Radius,
      ∃ s : Sweep (p.tr i) (slots r),
        s.Valid (B r i) (r.n i) (power r i)
          (v * src r i) (v * tgt r i) (u p z i) := by
  obtain ⟨K, hK⟩ := ha.terminal
  have hr : 0 < (1 : ℝ) / r.P.ram := one_div_pos.mpr (Nat.cast_pos.mpr r.P.ram_pos)
  let b : Ball r.P.p := ⟨z, deep_zero_iff.mp (ha.depth.deep.mono hr.le)⟩
  filter_upwards [sized r, gap r K] with i sz hk v
  refine sweep (z := b) (r' := (1 / r.P.ram) / r.P.Q) _ (sz v) ha.depth hr.le
    (rone r) (ha.analytic i) _ ?_ ?_ ?_ ?_
  · intro x
    have h := hK i x _ hk
    rw [Tilt.smul_eq_kummer ha.depth.ne_zero (ha.fixed _), mul_comm] at h
    exact h
  · let y : Ball r.P.p := ⟨(p.d i).y (p.tr i).c z, (p.d i).int _ _ b.property⟩
    apply depth_root (x := y) (r.dial_positive i).Q_pos
    exact (ha.center i z).trans ha.depth
  · exact div_lt_self hr (qgt r)
  · rw [ratio]
    ring

structure Pack (z : Tilt r.P.p (Cp r.P.p)) where
  s (i) (v : r.Radius) : Sweep (p.tr i) (slots r)
  valid : ∀ᶠ i in UFrame.omega.f, ∀ v : r.Radius,
    (s i v).Valid (B r i) (r.n i) (power r i)
      (v * src r i) (v * tgt r i) (u p z i)

variable {p} {z : Tilt r.P.p (Cp r.P.p)}

lemma pack_exists (ha : p.Aligns z) : Nonempty (Pack p z) := by
  classical
  have hne (i) : Nonempty (Sweep (p.tr i) (slots r)) := sweep_nonempty ..
  let P (i) (v : r.Radius) (s : Sweep (p.tr i) (slots r)) :=
    s.Valid (B r i) (r.n i) (power r i) (v * src r i) (v * tgt r i) (u p z i)
  choose! s hs using fun i v (h : ∃s, P i v s) => h
  exact ⟨s, (sweeps p ha).mono (fun i hi v => hs i v (hi v))⟩

def Pack.streak (a : Pack p z) : Streak p where
  u := u p z
  ray i x v := (a.s i v).ray x
  basis i x v := (a.s i v).basis x

lemma eval_det (A : Mat (slots r) r.Stripe) (i) (v : r.Radius) :
    A.det i v = (Matrix.of (fun k j => A k j i v)).det := by
  let f : r.Stripe →+* AinfC r.P.p :=
    (Pi.evalRingHom (fun _ => AinfC _) v).comp (Pi.evalRingHom (fun _ => r.Radius → AinfC _) i)
  exact f.map_det A

lemma Pack.emits (a : Pack p z) (x : p.Thread) :
    Emission r (src r) (a.streak.P (p.point x)) (a.streak.T x) (a.streak.seq x) where
  soft ε he := by
    filter_upwards [a.valid, shallow r he, scale_ge r] with i hi sh sc v
    rw [eval_det]
    exact (((hi v).src (x i)).down (div_pos (np r i) (sp r i)) (sc v)).mono sh
  nil k j := a.valid.mono fun i hi v => (hi v).nil (x i) k j

lemma Pack.converges (a : Pack p z) :
    Focus r (tgt r) (a.streak.P p.c) := by
  refine ⟨fun i v => teich _ (a.s i v).shift,
    Matrix.of (fun k j i v => (a.s i v).target k j), ?_, ?_, ?_⟩
  · intro ε he
    filter_upwards [a.valid, shallow r he, cap r] with i hi sh cp v
    rw [eval_det]
    exact ((hi v).tgt.down (div_pos (np r i) (tp r i)) cp).mono sh
  · intro ε he
    rw [← show (slots r : ℝ) = r.C.m + 1 by simp [slots]]
    have hc : 1 - 1 / (slots r : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      have hd : (1 : ℝ) ≤ slots r := by exact_mod_cast Nat.succ_pos _
      exact ⟨sub_nonneg.mpr ((div_le_one (by positivity)).mpr hd),
        sub_le_self _ (by positivity)⟩
    filter_upwards [a.valid, fades r he] with i hi hf v
    obtain ⟨c, lo, up, hz⟩ := (hi v).depth
    have vp := (mul_pos (rb r v) (tp r i)).le
    refine ⟨_, hz.deep.mono (mul_le_mul_of_nonneg_right
      ((sub_le_self _ he.le).trans (le_mul_of_one_le_right hc.1 lo)) vp),
      hz.shallow.mono (mul_le_mul_of_nonneg_right ?_ vp), rfl⟩
    apply le_trans (mul_le_mul_of_nonneg_left (show c ≤ 1 + ε by linarith) hc.1)
    rw [mul_add, mul_one]
    exact add_le_add le_rfl (mul_le_of_le_one_left he.le hc.2)
  · intro k j
    filter_upwards [a.valid] with i hi v
    refine ⟨0, deep_zero, 0, 0, ?_⟩
    rw [mul_zero, mul_zero, add_zero]
    exact sub_eq_zero.mpr (congrArg (fun M => M k j) (hi v).focus)

lemma Pack.streak_valid (a : Pack p z) : a.streak.Valid where
  analytic i v := (a.s i v).analytic
  emission W x := by
    have : r.fuel W ((J r).Us W) = src r := funext (fuel_narrow _ _ _ _)
    rw [this]
    exact a.emits x
  focus W := by
    have : r.fuel W ((J r).Ut W) = tgt r := funext (fuel_narrow _ _ _ _)
    rw [this]
    exact a.converges
  broad W x := by
    change Soft r (r.fuel W (r.primary W .first).u) _
    rw [Run.fuel_primary]
    intro ε he
    filter_upwards [(a.emits x).soft ε he] with i hi v
    exact (hi v).down (div_pos (np r i) (r.energy_pos _ _)) (div_le_div_of_nonneg_left
      (np r i).le (sp r i) (energy_bound r i).1)

end Hermite

open Hermite in
public theorem streakAPI : StreakAPI := by
  intro r p z ha
  obtain ⟨a⟩ := pack_exists ha
  exact ⟨a.streak, a.streak_valid, fun _ _ => rep_spec ..⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
