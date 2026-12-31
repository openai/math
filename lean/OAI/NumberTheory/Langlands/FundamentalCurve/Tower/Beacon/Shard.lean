module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Beacon
public import OAI.NumberTheory.Langlands.Ballot
import OAI.NumberTheory.Langlands.SectorAPI

/-!
# Ballot shard placed at an addressed prime
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Beacon

open ArithmeticIntersections Arith _root_.MeasureTheory Filter TimeGroup
open scoped Ac

open scoped NNReal
open Arith.Place

variable {B : Base} [B.Valid] [Base.BallotAPI]
  {T : Tower B} (b : T.Beacon)


theorem unit_le {v : B.R.Place} {x y : v.Lat B.R.unit}
    (h : ∀ᵐ e ∂v.law, e.value x ≤ e.value y) : x.form ≤ y.form := by
  refine Lat.form_le_form.mpr ((Base.BallotAPI.ballot v).le fun e => ?_)
  exact (isClosed_le (Eval.continuous_value x) (Eval.continuous_value y)).closure_subset
    (Measure.dense_of_ae h e)

theorem unit_ext {v : B.R.Place} {x y : v.Lat B.R.unit}
    (h : ∀ᵐ e ∂v.law, e.value x = e.value y) : x.form = y.form :=
  le_antisymm (unit_le (h.mono fun _ he => he.le)) (unit_le (h.mono fun _ he => he.ge))

variable (z : ℝ) (p : Nat.Primes) (f g : Profile T.K)

theorem exists_shard (t : ℝ) : ∃ x : (B.prime p).Lat B.R.unit,
    ∀ᵐ e ∂(B.prime p).law, e.value x = t * deltaPrime p * f (b.address z p e) := by
  refine (Base.BallotAPI.ballot _).ae_lift
    (measurable_const.mul (f.measurable.comp (b.measurable_address z p))).aemeasurable ?_
  obtain ⟨C,hC⟩ := f.bdd
  exact ⟨|t * deltaPrime p| * C, .of_forall fun e => (abs_mul ..).le.trans
    (mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _))⟩

def shard (t) := (b.exists_shard z p f t).choose

theorem value_shard (t) : ∀ᵐ (e : (B.prime p).Eval) ∂(B.prime p).law, e.value (b.shard z p f t) =
    t * deltaPrime p * f (b.address z p e) :=
  (b.exists_shard z p f t).choose_spec

def ink (t : ℝ) : B.R.UnitForm := (b.shard z p f t).form

theorem ink_mono : Monotone (b.ink z p f) := by
  intro s t h
  apply unit_le
  filter_upwards [b.value_shard z p f s,b.value_shard z p f t] with e he he'
  rw [he,he']
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (deltaPrime_pos p).le)
    (f.nonneg _)

theorem ink_zero : b.ink z p f 0 = 0 := by
  refine unit_ext (y := 0) ?_
  filter_upwards [b.value_shard z p f 0] with e he
  rw [he,e.value_zero,zero_mul,zero_mul]

theorem ink_add_time (s t) : b.ink z p f (s+t) = b.ink z p f s + b.ink z p f t := by
  obtain ⟨_,hz,hv⟩ := value_plus (b.shard z p f s) (b.shard z p f t)
  refine Eq.trans (unit_ext ?_) hz
  filter_upwards [b.value_shard z p f (s+t),b.value_shard z p f s,b.value_shard z p f t]
    with e hx hy hw
  rw [hx,hv,hy,hw,add_mul,add_mul]

theorem ink_add (t) : b.ink z p (f+g) t = b.ink z p f t + b.ink z p g t := by
  obtain ⟨_,hz,hv⟩ := value_plus (b.shard z p f t) (b.shard z p g t)
  refine Eq.trans (unit_ext ?_) hz
  filter_upwards [b.value_shard z p (f+g) t,b.value_shard z p f t,b.value_shard z p g t]
    with e hx hy hw
  rw [hx,hv,hy,hw,Profile.add_apply,mul_add]

theorem ink_smul (c : ℝ≥0) (t : ℝ) :
    b.ink z p (c • f) t = b.ink z p f (c*t) := by
  apply unit_ext
  filter_upwards [b.value_shard z p (c • f) t,b.value_shard z p f (c*t)] with e hx hy
  rw [hx,hy,Profile.smul_apply]
  ring

theorem deg_ink (t) : (b.ink z p f t).deg =
    t * (deltaPrime p * ∫ e, f (b.address z p e) ∂B.P.law p) := by
  have h := integral_value (b.shard z p f t)
  rw [Lat.rank_eq, show B.R.unit.deg = 0 from B.R.deg_unit, sub_zero, B.weight_prime, div_one,
    integral_congr_ae (b.value_shard z p f t), integral_const_mul, mul_assoc] at h
  exact h.symm

theorem ink_nonpos {t} (ht : t ≤ 0) : b.ink z p f t ≤ 0 :=
  (b.ink_mono z p f ht).trans_eq (b.ink_zero ..)

theorem path_le_ink (t) : ∃ a ≤ 0, (B.prime p).path a ≤ b.ink z p f t := by
  obtain ⟨a,_,ha,_⟩ := (b.shard z p f t).near
  change (B.prime p).path a + 0 ≤ _ at ha
  rw [add_zero] at ha
  exact ⟨_,min_le_right a 0,((B.prime p).path_mono (min_le_left a 0)).trans ha⟩

theorem ink_apart {t} (ht : t ≤ 0) (h : f ⊓ g = 0) :
    IsLUB {b.ink z p f t,b.ink z p g t} 0 := by
  have k : (b.shard z p f t ⊔ b.shard z p g t).form = (0 : B.R.UnitForm) := by
    refine unit_ext (y := 0) ?_
    filter_upwards [b.value_shard z p f t,b.value_shard z p g t] with e hx hy
    have hs : Antitone (t * deltaPrime p * ·) := fun _ _ h => mul_le_mul_of_nonpos_left h
      (mul_nonpos_of_nonpos_of_nonneg ht (deltaPrime_pos p).le)
    rw [(Base.BallotAPI.ballot _).sup,hx,hy,e.value_zero, ← hs.map_min,
      ← Profile.inf_apply,h,Profile.zero_apply,mul_zero]
  exact k ▸ Lat.isLUB_form _ _

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Beacon
