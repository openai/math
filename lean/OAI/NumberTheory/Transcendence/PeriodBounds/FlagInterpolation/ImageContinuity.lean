module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.ScaleSplitting
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.ShearDefect
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.OrientationComparison

/-!
# Image continuity and stabilization
Compare especially OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Split.generic_fitting.
The splitting itself (at stabilization) will use Firefly's RankAdjunction.Fitting theorem.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter Matrix LimitStates
open scoped Alphabet

open FullBand Topology

variable {Ω : Type}

namespace Knob

variable {u : Ultrafilter Ω} {K : LogScale u} {a b : ℝ} {r : Ω → ℝ}

lemma double (h : Knob K b r) : Knob K b (r + r) := by
  obtain ⟨T,q,c,p,rfl⟩ := h
  exact ⟨T,q,c+c,add_pos p p,funext fun _ => (add_mul ..).symm⟩

lemma grows (h : Knob K b r) : Tendsto r u atTop := by
  obtain ⟨T,_,c,p,rfl⟩ := h
  exact T.grows.const_mul_atTop p

lemma low (h : Knob K b r) (lt : a < b) : ∀ᶠ ω in u, K.height ω ^ a ≤ r ω := by
  obtain ⟨T,q,c,p,rfl⟩ := h
  obtain ⟨d,lo,hi⟩ := exists_between lt
  filter_upwards [K.pow_gap lo c⁻¹, q.below d hi] with _ w z
  exact (inv_mul_le_iff₀ p).mp (w.trans z)

lemma high (h : Knob K b r) (lt : b < a) : ∀ᶠ ω in u, r ω ≤ K.height ω ^ a := by
  obtain ⟨T,q,c,p,rfl⟩ := h
  obtain ⟨d,lo,hi⟩ := exists_between lt
  filter_upwards [q.above d lo, K.pow_gap hi c] with _ w z
  exact (mul_le_mul_of_nonneg_left w p.le).trans z

lemma eval {B : Scale Ω} {K : LogScale B.U} (h : Knob K b r) : 0 ≤ B.eval r :=
  B.eval_nonneg (h.grows.eventually (eventually_ge_atTop 0))

end Knob

namespace Station

variable [Digit] [Stove] {B : Batch Ω} [B.VanishingBatch] {t : Therm}
  {S : Station B t} {P : PairGauge} {σ : ℕ → ℝ} {a b : ℝ} {r v : Ω → ℝ}
  {I : Type} [Finite I] {x y : ComplexBand B t I}

omit [Stove] [B.VanishingBatch] in
lemma rate_nonneg (S : Station B t) (b : ℝ) : 0 ≤ B.eval (S.rate b) :=
  B.eval_nonneg ((S.K.grows.eventually (eventually_ge_atTop 0)).mono fun _ h =>
    Real.rpow_nonneg h _)

omit [Stove] [B.VanishingBatch] in
lemma rate_mono (S : Station B t) (le : a ≤ b) : B.eval (S.rate a) ≤ B.eval (S.rate b) :=
  B.eval_mono ((S.K.grows.eventually (eventually_ge_atTop 1)).mono fun _ h =>
    Real.rpow_le_rpow_of_exponent_le h le)

omit [Stove] [B.VanishingBatch] in
lemma rate_knob (S : Station B t) (hp : 0 < b) : Knob S.K b (S.rate b) :=
  ⟨_, Pitch.pow S.K hp, 1, one_pos, funext fun _ => (one_mul _).symm⟩

lemma const_unit (S : Station B t) (p) : S.const Unit p = S.W.node p :=
  cfamily_unit _

lemma reach_mono (S : Station B t) (le : x ≤ y) : S.reachHt x ≤ S.reachHt y :=
  sub_le_sub (length_mono le) le_rfl

lemma Inside.rank (hx : S.Inside x) (r) :
    (x.dial r) ⊓ S.bottom I = (x ⊓ S.hood I r).dial r ∧
    S.reachHt (S.bottom I ⊔ x.dial r) = S.reachHt x - S.reachHt (x ⊓ S.hood I r) := by
  have rw1 : (x.dial r) ⊓ S.bottom I = (x ⊓ S.hood I r).dial r := by
    rw [hood, inf_comm _ (S.top I), ← inf_assoc, inf_eq_left.mpr hx.hi,
      dial_inf, dial_dial, neg_add_cancel, dial_zero]
  refine ⟨rw1, ?_⟩
  have val := valuation (x.dial r) (S.bottom I)
  rw [rw1, length_dial, length_dial, sup_comm] at val
  unfold reachHt
  linear_combination val

namespace Ready

variable (h : S.Ready P σ)
include h

lemma bottom_in : S.Inside (S.bottom I) := (h.bright_const base_in).toInside
lemma top_in : S.Inside (S.top I) := h.bright_top.toInside

lemma finite (hx : S.Inside x) (hy : S.Inside y) : x.Local y :=
  h.bright_top.sat.finite.of_mem ⟨hx.lo,hx.hi⟩ ⟨hy.lo,hy.hi⟩

lemma iris_anti (le : B.eval r ≤ B.eval v) : S.projectedFlagBand I v ≤ S.projectedFlagBand I r :=
  sup_le_sup le_rfl (h.top_in.mx.real.dial_anti le)

lemma hood_mono (le : B.eval r ≤ B.eval v) : S.hood I r ≤ S.hood I v :=
  inf_le_inf (h.bottom_in.mx.real.dial_anti (by
    rw [Pi.neg_def, Pi.neg_def, B.eval_neg, B.eval_neg]; exact neg_le_neg le)) le_rfl

lemma bulb_anti : Antitone (S.bulb I) := fun _ _ le => h.iris_anti (S.rate_mono le)
lemma veil_mono : Monotone (S.veil I) := fun _ _ le => h.hood_mono (S.rate_mono le)

lemma iris_in (p : 0 ≤ B.eval r) : S.Inside (S.projectedFlagBand I r) :=
  ⟨h.bottom_in.mx.sup (h.top_in.mx.dial _), le_sup_left,
    sup_le h.bottom_top (h.top_in.mx.real.dial_le p)⟩

lemma hood_in (p : 0 ≤ B.eval r) : S.Inside (S.hood I r) :=
  ⟨(h.bottom_in.mx.dial _).inf h.top_in.mx,
    le_inf (h.bottom_in.mx.real.le_dial (by rwa [Pi.neg_def, B.eval_neg, neg_nonpos]))
      h.bottom_top, inf_le_right⟩

lemma bulb_in (b) : S.Inside (S.bulb I b) := h.iris_in (S.rate_nonneg b)
lemma veil_in (b) : S.Inside (S.veil I b) := h.hood_in (S.rate_nonneg b)

lemma reach_real (hx : S.Inside x) :
    algebraMap ℝ _ (S.reachHt x).toReal = S.reachHt x :=
  (h.finite hx h.bottom_in).lift_length_sub

lemma bulb_read (b) :
    S.reachHt (S.bulb Unit b) = algebraMap ℝ _ (reserve S.K S.N S.W b * t.width) := by
  refine (h.reach_real (h.bulb_in b)).symm.trans (congrArg (algebraMap ℝ _) ?_)
  rw [reachHt, bulb, projectedFlagBand, sup_comm, length_sup, add_sub_cancel_left, top, bottom,
    S.const_unit, S.const_unit, reserve, div_mul_cancel₀ _ h.width.ne']
  rfl

lemma reserve_anti : Antitone (reserve S.K S.N S.W) := by
  intro a b le
  have q := S.reach_mono (h.bulb_anti (I := Unit) le)
  rw [h.bulb_read, h.bulb_read, (algebraMap_strictMono _).le_iff_le] at q
  exact (mul_le_mul_iff_of_pos_right h.width).mp q

lemma countable : (reserveDiscontinuities S.K S.N S.W).Countable :=
  h.reserve_anti.countable_not_continuousAt

-- Squeeze at the specified continuity point, as in *Arithmetic estimates*.
lemma iris_knob_unit (b0 : S.Calm b) (k : Knob S.K b r) :
    S.projectedFlagBand Unit r = S.bulb Unit b := by
  let z := (S.reachHt (S.projectedFlagBand Unit r)).toReal
  have z_eq : algebraMap ℝ _ z = S.reachHt (S.projectedFlagBand Unit r) :=
    h.reach_real (h.iris_in k.eval)
  have c : ContinuousAt (reserve S.K S.N S.W) b := not_not.mp b0.avoid
  have real : z = reserve S.K S.N S.W b * t.width := by
    apply le_antisymm
    · apply ge_of_tendsto (x := 𝓝[<] b) (c.continuousWithinAt.tendsto.mul_const _)
      filter_upwards [self_mem_nhdsWithin] with a le
      rw [← (algebraMap_strictMono (Ht B.U)).le_iff_le, ← h.bulb_read, z_eq]
      exact S.reach_mono (h.iris_anti (B.eval_mono (k.low le)))
    · apply le_of_tendsto (x := 𝓝[>] b) (c.continuousWithinAt.tendsto.mul_const _)
      filter_upwards [self_mem_nhdsWithin] with a le
      rw [← (algebraMap_strictMono (Ht B.U)).le_iff_le, ← h.bulb_read, z_eq]
      exact S.reach_mono (h.iris_anti (B.eval_mono (k.high le)))
  rw [real, ← h.bulb_read, reachHt, reachHt, sub_left_inj] at z_eq
  rcases le_total (B.eval (S.rate b)) (B.eval r) with le | le
  · exact eq_of_length_le (h.iris_anti le) z_eq.le
  · exact (eq_of_length_le (h.iris_anti le) z_eq.ge).symm

end Ready

variable [StateSpace.DialLaw]

lemma dial_cfamily (x : I → ComplexBand B t Unit) (r) :
    (cfamily x).dial r = cfamily (fun i => (x i).dial r) := by
  rw [cfamily_eq, cfamily_eq, creindex_eq, creindex_eq, cpile_eq, cpile_eq,
    dial_reindex, dial_reindex, dial_pile]

lemma iris_many (S : Station B t) (r) :
    S.projectedFlagBand I r = cfamily (fun _ => S.projectedFlagBand Unit r) := by
  simp only [projectedFlagBand, top, bottom, S.const_unit]
  rw [cfamily_sup, ← dial_cfamily]
  rfl

lemma hood_many (S : Station B t) (r) :
    S.hood I r = cfamily (fun _ => S.hood Unit r) := by
  simp only [hood, top, bottom, S.const_unit]
  rw [cfamily_inf, ← dial_cfamily]
  rfl

lemma bulb_many (S : Station B t) (b) :
    S.bulb I b = cfamily (fun _ => S.bulb Unit b) := S.iris_many _

lemma veil_many (S : Station B t) (b) :
    S.veil I b = cfamily (fun _ => S.veil Unit b) := S.hood_many _

namespace Ready

variable (h : S.Ready P σ)
include h

lemma iris_knob (b0 : S.Calm b) (k : Knob S.K b r) :
    S.projectedFlagBand I r = S.bulb I b := by
  rw [iris_many, bulb_many, h.iris_knob_unit b0 k]

omit [StateSpace.DialLaw] in
lemma rank_top (r) :
    S.reachHt (S.projectedFlagBand I r) = S.reachHt (S.top I) - S.reachHt (S.hood I r) := by
  rw [projectedFlagBand, (h.top_in.rank r).2, inf_eq_right.mpr (show S.hood I r ≤ _ from inf_le_right)]

lemma hood_knob (b0 : S.Calm b) (k : Knob S.K b r) :
    S.hood I r = S.veil I b := by
  have e := congrArg S.reachHt (h.iris_knob (I := I) b0 k)
  rw [h.rank_top, bulb, h.rank_top, sub_right_inj, reachHt, reachHt, sub_left_inj] at e
  rcases le_total (B.eval r) (B.eval (S.rate b)) with le | le
  · exact eq_of_length_le (h.hood_mono le) e.ge
  · exact (eq_of_length_le (h.hood_mono le) e.le).symm

end Ready

omit [StateSpace.DialLaw] in
def lengthScore : Score (ComplexBand B t I) (Ht B.U) where
  length x := x.length
  strict _ _ lt := lt_of_not_ge fun ge => lt.ne (eq_of_length_le lt.le ge)
  valn x y := (add_comm ..).trans (valuation x y)

omit [StateSpace.DialLaw] in
lemma merit_D (x y : ComplexBand B t I) : lengthScore.D x y = x.D y := by
  change (x ⊔ y).length - y.length = _
  rw [length_sup, add_sub_cancel_left]

omit [StateSpace.DialLaw] in
def lengthAdjunction (B : Batch Ω) [B.VanishingBatch] (t : Therm) (I : Type) [Finite I] (r : Ω → ℝ) :
    RankAdjunction (lengthScore (B := B) (t := t) (I := I)) (lengthScore (B := B) (t := t) (I := I)) where
  push x := x.dial r
  pull x := x.dial (-r)
  rank x y := by
    rw [merit_D, merit_D, ← D_dial x _ r, dial_dial, neg_add_cancel, dial_zero]

lemma Ready.fitting (h : S.Ready P σ) (b0 : S.Calm b) (k : Knob S.K b r) :
    (lengthAdjunction B t I r).Fitting (S.bottom I) (S.top I) (S.bulb I b) (S.veil I b) where
  le := h.bottom_top
  low := h.bottom_in.mx.real.dial_le k.eval
  high := h.top_in.mx.real.dial_le k.eval
  image_eq := h.iris_knob b0 k
  kernel_eq := (inf_comm ..).trans (h.hood_knob b0 k)
  square := by
    change _ ⊔ ((_ : ComplexBand B t I).dial r).dial r = _
    rw [dial_dial]
    exact h.iris_knob b0 k.double

namespace Ready

variable (h : S.Ready P σ) (b0 : S.Calm b)
include h b0

lemma active (k : Knob S.K b r) (hx : S.Inside x) :
    S.bottom I ⊔ x.dial r = x ⊓ S.bulb I b :=
  (h.fitting b0 k).active hx.lo hx.hi (hx.mx.real.dial_le k.eval)

lemma current_prism : S.ComplementarySubbands (S.bulb I b) (S.veil I b) where
  red := h.bulb_in b
  blue := h.veil_in b
  shard := shard_of_axes (h.fitting b0 (S.rate_knob b0.pos)).axes
  regen hx := ((h.fitting b0 (S.rate_knob b0.pos)).axes_of_self hx.lo hx.hi
    (hx.mx.real.dial_le (S.rate_nonneg _))).sup

lemma splinter : S.HeightSplit I b where
  toComplementarySubbands := h.current_prism b0
  image := fun k => h.iris_knob b0 k
  kernel := fun k => h.hood_knob b0 k
  active := fun k _ hx => h.active b0 k hx
  defect {r} k {x y} hx hy le := by
    have eq : y.dial r ⊔ x = (y ⊓ S.bulb I b) ⊔ x := by
      rw [← h.active b0 k hy, sup_comm (S.bottom I), sup_assoc, sup_eq_right.mpr hx.lo]
    have f := lengthScore.meet (y ⊓ S.bulb I b) x
    rw [inf_comm _ x, ← inf_assoc, inf_eq_left.mpr le] at f
    rw [← merit_D, lengthScore.join, eq, ← lengthScore.join, f]
    simp [reachHt, lengthScore]

end Ready
end Station
end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
