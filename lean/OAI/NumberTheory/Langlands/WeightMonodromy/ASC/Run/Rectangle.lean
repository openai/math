module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Game
public import OAI.NumberTheory.Langlands.PNT.ThetaIntegral.ThetaIntegral
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Beat
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Bands
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Rectangle PNT and prime count

Passive sensor ignition only needs a rectangle lower bound.
Use the integrated theta remainder to avoid a T² loss.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run

open ArithmeticGeometry.Langlands

open GaloisReciprocity

open Real _root_.MeasureTheory PNT Set

variable {K : Sky} {b c : Plate} {k : Knobs}

theorem cylinder (u v : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ z : K.Z, if z.1.toAdd ∈ Ioc u v then f z.1.toAdd else 0 ∂K.κ) =
      ∫ x in Ioc u v, f x := by
  have h : MeasurePreserving (fun z : K.Z => z.1.toAdd) K.κ volume :=
    TimeGroup.preserving_toAdd.comp measurePreserving_fst
  rw [← integral_indicator measurableSet_Ioc, ← h.map_eq,
    integral_map h.measurable.aemeasurable (hf.indicator measurableSet_Ioc).aestronglyMeasurable]
  simp [Set.indicator]

def tap (b : Plate) (p : Nat.Primes) (x : ℝ) : ℝ :=
  if x + primes.L p ∈ Ioc b.lo b.hi then exp x * primes.L p else 0

variable (t : Tune k) (hb : High k b) (hc : Low k c)
include t hb

theorem full_mass :
    (b.X K .high).mass = (exp b.hi - exp b.lo)*k.a := by
  rw [← integral_exp, intervalIntegral.integral_of_le hb.le,
    ← integral_mul_const, ← cylinder (K := K) _ _ (continuous_exp.measurable.mul_const k.a)]
  unfold Shape.mass
  change (b.X K .high).thick.moment = _
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  dsimp only
  rw [thick_apply, hb.age, max_eq_left t.a.le]
  split
  · rfl
  · exact mul_zero _

include hc

theorem tap_area (p : Nat.Primes) :
    (shot p).area (b.X K .high) (c.X K .low) =
      (k.r * k.a) * ∫ x in Ioc c.lo c.hi, tap b p x := by
  have m : Measurable (tap b p) := Measurable.ite
    ((measurable_id.add_const _) measurableSet_Ioc) (by fun_prop) measurable_const
  change K.contact p 1 (c.X K .low).thick (b.X K .high).thick = _
  rw [Sky.contact, ← cylinder (K := K) _ _ m,
    ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  simp [thick_apply, hb.age, hc.age, t.a.le, t.r.le, Sky.disp, TimeGroup.scale, tap]
  split_ifs <;> ring

omit t hb hc in
theorem tap_int (b c : Plate) (p) :
    Integrable (tap b p) (volume.restrict (Ioc c.lo c.hi)) := by
  have m : MeasurableSet {x | x + primes.L p ∈ Ioc b.lo b.hi} :=
    (measurable_id.add_const _) measurableSet_Ioc
  have i := (continuous_exp.mul_const (primes.L p)).integrableOn_Ioc
    (μ := volume) (a := c.lo) (b := c.hi)
  unfold tap
  apply (Integrable.indicator i m).congr
  exact .of_forall fun x => by simp [Set.indicator]

omit t in
theorem tap_sum {x} (hx : x ∈ Ioc c.lo c.hi) :
    ∑ p ∈ k.band, tap b p x = exp x * theta (b.hi-x) - exp x * theta (b.lo-x) := by
  have sub := primes.through_mono (exp_le_exp.mpr (sub_le_sub_right hb.le x))
  rw [← mul_sub, theta_eq, theta_eq, ← Finset.sum_sdiff_eq_sub sub, Finset.mul_sum]
  unfold tap
  rw [← Finset.sum_filter]
  congr 1
  ext p
  rw [Finset.mem_filter, Finset.mem_sdiff, primes.mem_through, primes.mem_through,
    ← primes.exp_L, exp_le_exp, exp_le_exp, not_le]
  exact ⟨fun hp => ⟨le_sub_iff_add_le'.mpr hp.2.2, sub_lt_iff_lt_add'.mpr hp.2.1⟩,
    fun hp => ⟨Pack.mem_band.mpr
      ⟨by linarith [hx.2, hc.hi, hb.lo], by linarith [hx.1, hc.lo, hb.hi]⟩,
      sub_lt_iff_lt_add'.mp hp.2, le_sub_iff_add_le'.mp hp.1⟩⟩

local notation "cost" p:arg => (primes.L p / (primes.q p : ℝ))
local notation "X" => (b.X K Side.high)
local notation "Y" => (c.X K Side.low)

omit t hb hc in
theorem cost_nn (p) : 0 ≤ cost p :=
  div_nonneg (primes.L_pos p).le (primes.pos p).le

theorem tap_loss (p) : (shot p).area X Y ≤ 2*k.r*k.s * cost p := by
  let M := 2 * exp k.T * cost p
  have m : 0 ≤ M := mul_nonneg (by positivity) (cost_nn p)
  rw [tap_area t hb hc, show 2*k.r*k.s * cost p = (k.r*k.a)*M by
    unfold M; rw [← k.area_age]; ring]
  apply mul_le_mul_of_nonneg_left _ (mul_pos t.r t.a).le
  calc
    _ ≤ ∫ _ in Ioc c.lo c.hi, M := by
      apply integral_mono (tap_int ..) (integrable_const _)
      intro x
      rw [tap]
      split
      · rename_i h
        apply le_trans _ (mul_le_mul_of_nonneg_right
          ((exp_le_exp.mpr h.2).trans hb.top) (cost_nn p))
        rw [exp_add, primes.exp_L, mul_assoc, mul_div_cancel₀ _ (primes.pos _).ne']
      · exact m
    _ ≤ M := by
      simp only [setIntegral_const, volume_real_Ioc, smul_eq_mul]
      exact mul_le_of_le_one_left m (max_le (by linarith [hc.lo, hc.hi]) zero_le_one)

variable {C : ℝ}

theorem box_main (h : Beat C) :
    (Y).mass * (X).mass - (12*C*exp (1/2))*k.r*k.s*exp (-k.T/2) ≤
      ∑ p ∈ k.band, (shot p).area X Y := by
  have win {u} (lo : b.lo ≤ u) (hi : u ≤ b.hi) :=
    abs_le.mp (h.window (c := u) (T := k.T+1) hc.le hc.top
      (by linarith [t.big, hb.lo, hc.hi]) (by linarith [hb.hi, hc.lo]))
  simp_rw [tap_area t hb hc]
  rw [← Finset.mul_sum, ← integral_finsetSum _ (fun p _ => tap_int b c p),
    integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => tap_sum hb hc hx),
    integral_sub (theta_int ..) (theta_int ..)]
  calc
    _ = (k.r*k.a) * ((c.hi - c.lo) * (exp b.hi - exp b.lo)
          - 12*C*exp ((k.T+1)/2)) := by
      rw [full_mass t hb, show (Y).mass = _ from thick_mass hc.le (hc.age_pos t).le .low,
        hc.age, ← k.area_age,
        show exp ((k.T+1)/2) = exp (1/2) * exp k.T * exp (-k.T/2) by
          rw [← exp_add, ← exp_add]; ring_nf]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
      linarith only [(win hb.le le_rfl).1, (win le_rfl hb.le).2]) (mul_pos t.r t.a).le

theorem drop_box (h : Beat C) (n : 12*C*exp (1/2) ≤ k.N) (n' : 2 ≤ k.N)
    (bad : Finset Nat.Primes) (m : Pack.mass bad ≤ k.J^(-0.9 : ℝ)) :
    (Y).mass * (X).mass - k.rect ≤ ∑ p ∈ k.band \ bad, (shot p).area X Y := by
  rw [show k.band \ bad = k.band \ (k.band ∩ bad) by ext; simp,
    Finset.sum_sdiff_eq_sub Finset.inter_subset_left]
  have lost : ∑ p ∈ k.band ∩ bad, (shot p).area X Y ≤
      2*k.r*k.s * k.J^(-0.9 : ℝ) := by
    apply (Finset.sum_le_sum (fun p _ => tap_loss t hb hc p)).trans
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (le_trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        (fun p _ _ => cost_nn p)) m) (by positivity [t.r, t.s])
  apply le_trans _ (sub_le_sub (box_main t hb hc h) lost)
  rw [sub_sub, Knobs.rect, mul_add]
  have s := t.s
  have r := t.r
  have j := t.j
  gcongr

omit t hb hc

public theorem rectangle [ThetaIntegral] :
    ∃ N > 0, ∀ k K, Tune k → k.N = N → Rectangle k K := by
  obtain ⟨C,h⟩ := beat
  let N := max 2 (12*C*exp (1/2))
  have n' : 2 ≤ N := le_max_left _ _
  exact ⟨N, by linarith only [n'], fun k K t e b c hb hc =>
    drop_box t hb hc h (e.symm ▸ le_max_right _ _) (e.symm ▸ n')⟩

public theorem count [ThetaIntegral] :
    ∃ D > 0, ∀ T : ℝ, 0 ≤ T → ∀ (I : Type) (_ : Fintype I) (q : I → Nat.Primes),
      Function.Injective q → (∀ i, q i ∈ Pack.band T (T + 1/100)) →
      (Fintype.card I : ℝ)*T ≤ D*exp T := by
  obtain ⟨C,h⟩ := beat
  refine ⟨(2*C + 1)*exp 2, by positivity [h.pos], ?_⟩
  intro T ht I _ q inj ok
  apply le_trans _ (h.upper ht)
  rw [theta_eq]
  calc
    _ = ∑ _ : I, T := by simp
    _ ≤ ∑ i, primes.L (q i) := Finset.sum_le_sum fun i _ => (Pack.mem_band.mp (ok i)).1
    _ = ∑ p ∈ Finset.univ.image q, primes.L p := (Finset.sum_image inj.injOn).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (by
      intro p hp
      obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hp
      rw [primes.mem_through, ← primes.exp_L, exp_le_exp]
      exact (Pack.mem_band.mp (ok i)).2.trans (by linarith)) (fun p _ _ => (primes.L_pos p).le)

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run
