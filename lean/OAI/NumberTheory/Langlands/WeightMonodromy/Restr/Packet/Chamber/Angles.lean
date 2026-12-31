module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chamber.Panels
public import OAI.NumberTheory.Langlands.BT.AptAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Estimates
import OAI.NumberTheory.Langlands.PrismScore
import OAI.NumberTheory.Langlands.BTMetric.Interval
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.IsRamp.RampLaw
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-!
# Orthant test for clean intersection

Two independent generic profile ramps determine scores in a positive
quadrant by scaled joins. After specialization, their endpoints are
clean (strips disjoint) iff the quadrant remains affine.

For the forward direction, the strips contain the needles, so the
quadrant remains a join. On each axis the ray is always geodesic.
Thus affinity follows by interpolation monotonicity and rank.

Conversely, radial lengths in the quadrant are prescribed even after
specialization. Midpoint-affinity then forces isometry on the axes
cross (`orthant_axes`, CAT inequality). This is enough to deduce
cleanliness at every depth.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chamber

open Real Set

variable {X : Type} [Lattice X] [Ranked X] [BT X]

section

variable [MetricSpace X] [BTMetric X] {o x y : X}

private lemma via_meet (x y : X) :
    dist x y ^ 2 = dist (x ⊓ y) x ^ 2 + dist (x ⊓ y) y ^ 2 := by
  rw [BTMetric.dist_sq, dist_eq_d₂, dist_eq_d₂, d₂_inf_sq, inf_comm, d₂_inf_sq]

private lemma radial (h : x ⊓ y = o) :
    dist (x ⊔ y) o ^ 2 = dist x o ^ 2 + dist y o ^ 2 := by
  rw [dist_comm x, dist_comm y, ← h, BTMetric.dist_sup_inf, via_meet]

private lemma corner (hx : o ≤ x) (hy : o ≤ y)
    (h : dist x y ^ 2 = dist x o ^ 2 + dist y o ^ 2) : x ⊓ y = o := by
  have he := le_inf hx hy
  rw [via_meet, dist_comm x o, dist_comm y o] at h
  have z : dist o (x ⊓ y) ^ 2 ≤ 0 := by
    linarith only [h, BTMetric.dist_sq_add_le_of_le he inf_le_left,
      BTMetric.dist_sq_add_le_of_le he inf_le_right]
  exact (dist_eq_zero.mp (sq_eq_zero_iff.mp (z.antisymm (sq_nonneg _)))).symm

end

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
variable {o : X} (R : Prism L o)

/-- Uniform disjointness of specialized strips. -/
def Clean (u v : L) : Prop :=
  ∀ H, 0 ≤ H → R.strip 0 H u ⊓ R.strip 0 H v ≤ o

lemma Clean.direct {R : Prism L o} {u v : L} (h : Clean R u v) : u ⊓ v = ⊥ := by
  have e := rk_mono ((le_inf (R.strip_mono 0 1 inf_le_left)
    (R.strip_mono 0 1 inf_le_right)).trans (h 1 zero_le_one))
  rw [R.rk_strip zero_le_one, sub_zero, one_mul, shift_zero] at e
  exact (eq_of_le_of_rk_ge bot_le (le_trans (by linarith only [e]) (rk_nonneg ⊥))).symm

def mixed (p q : ℝ → L) (a b) :=
  (Score.ramp p).scale a ⊔ (Score.ramp q).scale b

lemma mixed_bounded (p q : ℝ → L) (a b) : (mixed p q a b).Bounded :=
  ((Score.ramp_bounded p).scale _).sup ((Score.ramp_bounded q).scale _)

lemma mixed_nonneg (p q : ℝ → L) {a : ℝ} (ha : 0 ≤ a) (b) : 0 ≤ mixed p q a b :=
  le_sup_of_le_left (Score.range_scale_ramp p ha).1

def IsAffine [MetricSpace X] (p q : ℝ → L) : Prop :=
  ∀ ⦃a b c d⦄, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
    interp (R.send (mixed p q a b)) (R.send (mixed p q c d)) (1/2) =
      R.send (mixed p q ((a+c)/2) ((b+d)/2))

variable {p q : ℝ → L} {m n a b : ℝ}

private def scaled (p : ℝ → L) (a : ℝ) : Score2 L :=
  ⟨_, ((Score.ramp_bounded p).scale a).l2⟩

private lemma base (hp : IsRamp p m) (ha : 0 ≤ a) {t : ℝ} (ht : 0 < t) :
    ((Score.ramp p).scale a).ge t ≤ p 1 := by
  rcases ha.eq_or_lt with e|k
  · rw [← e, Score.scale_zero, Score.zero_def, Score.ge_constant, ite_eq_right ht.not_ge]
    exact bot_le
  rw [Score.ge_scale _ k]
  exact (((Score.ramp p).ge_le_gt (by simpa using div_pos ht k : 1-1 < t/a))).trans_eq
    (hp.gt ⟨zero_le_one,le_rfl⟩)

private lemma base_meet (hp : IsRamp p m) (hq : IsRamp q n) (hd : p 1 ⊓ q 1 = ⊥)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : scaled p a ⊓ scaled q b = 0 := by
  refine le_antisymm ?_ (le_inf ((Score.range_scale_ramp _ ha).1 : (0 : Score L) ≤ _)
    (Score.range_scale_ramp _ hb).1)
  change ((Score.ramp p).scale a ⊓ (Score.ramp q).scale b) ≤ 0
  rw [Score.zero_def, Score.le_def]
  intro t
  rw [Score.ge_inf, Score.ge_constant]
  split
  · exact le_top
  · exact (inf_le_inf (base hp ha (by order)) (base hq hb (by order))).trans_eq hd

lemma mixed_mean (hp : IsRamp p m) (hq : IsRamp q n) (hd : p 1 ⊓ q 1 = ⊥)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (mixed p q a b).mean = a * (m/2) + b * (n/2) := by
  have h := Score2.mean_sup_add_mean_inf (scaled p a) (scaled q b)
  rw [base_meet hp hq hd ha hb, Score2.toScore_zero, Score.mean_zero, add_zero] at h
  change (mixed p q a b).mean =
    ((Score.ramp p).scale a).mean + ((Score.ramp q).scale b).mean at h
  rw [h, Score.mean_scale _ ha, Score.mean_scale _ hb, hp.mean, hq.mean]

variable [RankCC X]

private lemma sends_mixed (p q : ℝ → L) (a b) :
    R.Sends (mixed p q a b) (R.send (mixed p q a b)) :=
  R.sends_bounded (mixed_bounded ..)

variable [MetricSpace X] [BTMetric X]

private lemma dist_mix (hp : IsRamp p m) (hq : IsRamp q n) (hd : p 1 ⊓ q 1 = ⊥)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    dist (R.send (mixed p q a b)) o ^ 2 =
    dist (R.needle p a) o ^ 2 + dist (R.needle q b) o ^ 2 := by
  rw [dist_eq_d₂, dist_eq_d₂, dist_eq_d₂, (sends_mixed R p q a b).d₂_base,
    (R.sends_needle p a).d₂_base, (R.sends_needle q b).d₂_base]
  exact radial (base_meet hp hq hd ha hb)

private lemma dist_ray (p : ℝ → L) (ha : 0 ≤ a) :
    dist (R.needle p a) o = a * (Score.ramp p).d2 0 := by
  rw [dist_eq_d₂, (R.sends_needle p a).d₂_base]
  simpa using Score.d2_scale (Score.ramp p) 0 ha

lemma dist_needles (p : ℝ → L) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    dist (R.needle p a) (R.needle p b) = |a-b| * (Score.ramp p).d2 0 := by
  apply le_antisymm
  · rw [dist_eq_d₂, ← Score.d2_scale_scale _ ha hb]
    exact (R.sends_needle p a).d₂_le (R.sends_needle p b)
  · rcases le_total a b with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub, sub_mul,
        ← dist_ray R p hb, ← dist_ray R p ha, dist_comm (R.needle p a) (R.needle p b)]
      exact sub_le_iff_le_add.mpr (dist_triangle ..)
    · rw [abs_of_nonneg (sub_nonneg.mpr h), sub_mul, ← dist_ray R p ha, ← dist_ray R p hb]
      exact sub_le_iff_le_add.mpr (dist_triangle ..)

variable [BT.Flat X]

lemma mid_needle (p : ℝ → L) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    interp (R.needle p a) (R.needle p b) (1/2) = R.needle p ((a+b)/2) := by
  have := BT.cat X
  have hc : 0 ≤ (a+b)/2 := by positivity
  refine (eq_interp (by norm_num) (by norm_num) ?_ ?_).symm
  · rw [dist_needles R p hc ha, dist_needles R p ha hb,
      show (a+b)/2-a = -((a-b)/2) by ring, abs_neg, abs_div, show |(2:ℝ)| = 2 by norm_num]
    exact le_of_eq (by ring)
  · rw [dist_needles R p hc hb, dist_needles R p ha hb,
      show (a+b)/2-b = (a-b)/2 by ring, abs_div, show |(2:ℝ)| = 2 by norm_num]
    exact le_of_eq (by ring)

lemma affine_of_clean (hp : IsRamp p m) (hq : IsRamp q n)
    (h : Clean R (p 1) (q 1)) : IsAffine R p q := by
  intro a b c d ha hb hc hd
  let z u v := R.send (mixed p q u v)
  have join {u v} (hu : 0 ≤ u) (hv : 0 ≤ v) :
      z u v = R.needle p u ⊔ R.needle q v :=
    send_join (R.sends_needle _ _) (R.sends_needle _ _) (sends_mixed R _ _ _ _)
      (Score.range_scale_ramp p hu).1 (Score.range_scale_ramp q hv).1
      ((inf_le_inf (needle_inside R hp hu (le_max_left u v))
        (needle_inside R hq hv (le_max_right u v))).trans (h _ (le_max_of_le_left hu)))
  have rank {u v} (hu : 0 ≤ u) (hv : 0 ≤ v) :
      rk (z u v) = u * (m/2) + v * (n/2) + rk o :=
    sub_eq_iff_eq_add.mp ((sends_mixed R p q u v).rk_sub.trans
      (mixed_mean hp hq h.direct hu hv))
  have hf : 0 ≤ (a+c)/2 := by positivity
  have hg : 0 ≤ (b+d)/2 := by positivity
  change interp (z a b) (z c d) _ = z _ _
  refine (eq_of_le_of_rk_ge ?_ ?_).symm
  · rw [join hf hg, join ha hb, join hc hd,
      ← mid_needle R p ha hc, ← mid_needle R q hb hd]
    exact sup_le (BT.interp_mono le_sup_left le_sup_left _)
      (BT.interp_mono le_sup_right le_sup_right _)
  · rw [BT.rk_interp _ _ (by norm_num) (by norm_num), rank ha hb, rank hc hd, rank hf hg]
    exact le_of_eq (by ring)

private lemma cross_needle (hp : IsRamp p m) (hq : IsRamp q n)
    (hd : p 1 ⊓ q 1 = ⊥) (h : IsAffine R p q)
    {T : ℝ} (hT : 0 ≤ T) :
    R.needle p T ⊓ R.needle q T = o := by
  have := BT.cat X
  let f a b := R.send (mixed p q (T*a) (T*b))
  have e₁ : f 1 0 = R.needle p T := by
    unfold f mixed
    rw [mul_one, mul_zero, Score.scale_zero, Score.zero_def,
      sup_eq_left.mpr (Score.range_scale_ramp p hT).1]
    rfl
  have e₂ : f 0 1 = R.needle q T := by
    unfold f mixed
    rw [mul_one, mul_zero, Score.scale_zero, Score.zero_def,
      sup_eq_right.mpr (Score.range_scale_ramp q hT).1]
    rfl
  refine corner (R.le_needle p hT) (R.le_needle q hT) ?_
  conv_lhs => rw [← e₁, ← e₂]
  refine orthant_axes o f _ _ ?_ ?_
  · intro a b ha hb
    unfold f
    rw [dist_mix R hp hq hd (mul_nonneg hT ha) (mul_nonneg hT hb),
      dist_ray R p (mul_nonneg hT ha), dist_ray R q (mul_nonneg hT hb),
      dist_ray R p hT, dist_ray R q hT]
    ring
  · intro a b c d ha hb hc hd
    unfold f
    rw [h (mul_nonneg hT ha) (mul_nonneg hT hb) (mul_nonneg hT hc) (mul_nonneg hT hd)]
    ring_nf

open _root_.Filter
open scoped Topology

lemma clean_of_affine (hp : IsRamp p m) (hq : IsRamp q n)
    (hd : p 1 ⊓ q 1 = ⊥) (h : IsAffine R p q) :
    Clean R (p 1) (q 1) := by
  intro H hH
  have e : (1:ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hr (w) : rk (R.strip 0 H w) = rk o + H * rk w := by
    rw [R.rk_strip hH, shift_zero, sub_zero]
  have lower : rk o + H * ((m+n)*1) ≤ rk (R.strip 0 H (p 1) ⊔ R.strip 0 H (q 1)) := by
    let f (t : ℝ) := rk o + H * ((m+n)*t)
    have lim : ContinuousWithinAt f (Iio 1) 1 := by unfold f; fun_prop
    apply le_of_tendsto lim
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht'
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨ht'.1.le, ht'.2.le⟩
    have htpos := sub_pos.mpr ht'.2
    have hT := div_nonneg hH htpos.le
    have hc := (inf_le_inf (R.shade_le hp hT ht) (R.shade_le hq hT ht)).trans_eq
      (cross_needle R hp hq hd h hT)
    rw [div_mul_cancel₀ _ htpos.ne'] at hc
    refine le_trans ?_ (rk_mono (sup_le_sup
      (R.strip_mono 0 H (hp.mono ht e ht.2))
      (R.strip_mono 0 H (hq.mono ht e ht.2))))
    have em := rk_sup_add_rk_inf (R.strip 0 H (p t)) (R.strip 0 H (q t))
    rw [hr, hr, hp.rk_eq ht, hq.rk_eq ht] at em
    unfold f
    linarith only [em, rk_mono hc]
  have flo (w) : o ≤ R.strip 0 H w := by simpa using R.le_strip 0 H w
  refine (eq_of_le_of_rk_ge (le_inf (flo _) (flo _)) ?_).ge
  have em := rk_sup_add_rk_inf (R.strip 0 H (p 1)) (R.strip 0 H (q 1))
  rw [hr, hr, hp.rk_eq e, hq.rk_eq e] at em
  linarith only [em, lower]

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chamber
