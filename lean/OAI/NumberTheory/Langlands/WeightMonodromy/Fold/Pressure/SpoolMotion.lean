module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Pressure.Spool
public import OAI.NumberTheory.Langlands.Arrows.Scene.Indicators.Pack
import OAI.NumberTheory.Langlands.BTMetric
import OAI.NumberTheory.Langlands.EN.WorldCost
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.Score.GapIntegral
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Normalized-distance control for successive heights

At heights in ratio 512. The reference data lie on rays; compare
minimizers. Use pressure at the larger height to control the energy
deficit by integrating. Combine with contraction from the smaller
height to control the distance after scaling to the larger height.
Finally pass to gaps between cuts.

This step works at the actual state metric level (squared distance);
a precursor of this file used a more direct lasting-cuts method
which varied the reference weight rather than using contraction.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Pressure

open Geometry.Langlands

open EN Thick Arrows Set _root_.MeasureTheory

private lemma gap_energy {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    (F G : Score2 L) {s t : ℝ} (h : t ≤ s) :
    (s-t)^2 * gap (F.ge s) (G.ge t) ≤ dist F G ^ 2 := by
  rw [Score2.dist_eq, Score.d2_sq_eq_integral, ← Score.pairLaw_gap, mul_comm,
    ← smul_eq_mul, ← setIntegral_const]
  have i : Integrable (fun p => (p.1 - p.2)^2) (F.pairLaw G) := by
    rw [← Score.law_pairGrid]
    exact (((F.realizes_fst G).memLp F.l2).sub ((F.realizes_snd G).memLp G.l2)).integrable_sq
  refine le_trans ?_ (setIntegral_le_integral (s := Ici s ×ˢ Iio t)
    i (Filter.Eventually.of_forall fun _ => sq_nonneg _))
  refine setIntegral_mono_on (integrable_const _).integrableOn i.integrableOn
    (measurableSet_Ici.prod measurableSet_Iio) fun p hp => ?_
  exact pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_sub hp.1 (le_of_lt hp.2)) _

/-- Cone cancellation in squared distances. -/
private lemma cone {X : Type*} [MetricSpace X] [Zero X] [CAT0Cone X]
    (x z : X) (r : ℝ) (hx : dist x 0 ≤ r / 512)
    (hd : dist x z ≤ 511/512 * r) :
    dist (dilate 512 x) z ^ 2 ≤ 511 * (r ^ 2 - dist z 0 ^ 2) := by
  have hi := dist_dilate_sq x z (by norm_num : (0:ℝ) ≤ 512) zero_le_one
  rw [one_dilate] at hi
  linear_combination hi + 512 * (pow_le_pow_left₀ dist_nonneg hd 2 - dist_sq_eq x z) +
    (512^2 - 512) * pow_le_pow_left₀ dist_nonneg hx 2

/-- Integrating the pressure difference. Here x is a minimizer and
y one of the local references. The rank identity (length)
makes prefix-pressure difference equal to reversed gap difference. -/
private lemma energy_deficit [EmAtlasTheorem]
    {K : LabelKit} {G H : Geo K} [Control G] [Split G] [Control H] [Split H] {A : ALab K}
    {c T m E : ℝ} (hc : 0 < c) (hT : 0 < T)
    (x : Em G A) (y : Em H A) (lo : 0 ≤ y) (hi : y ≤ .c _ _ (T / c))
    (ref : ∀ t, 0 ≤ t → t ≤ T/c → rk (y ⊓ .c _ _ t) = area m (T/c) t)
    (hlen : rk x = c * rk y)
    (press : ∀ t, 0 ≤ t → t ≤ T → rk (x ⊓ .c _ _ t) ≤ area m T t + E) :
    (c * dist y.state 0) ^ 2 - dist x 0 ^ 2 ≤ 2 * T * E := by
  have iy : Antitone fun t => gap y (shift 0 (c⁻¹ * t)) :=
    fun _ _ h => gap_anti_right (shift_mono_right _ (by gcongr)) _
  have ix : Antitone fun t => gap x (shift 0 t) :=
    fun _ _ h => gap_anti_right (shift_mono_right _ h) _
  have bound :
      (∫ t in (0:ℝ)..T, c * gap y (shift 0 (c⁻¹ * t))) ≤
        ∫ t in (0:ℝ)..T, gap x (shift 0 t) + E := by
    refine intervalIntegral.integral_mono_on hT.le (iy.intervalIntegrable.const_mul _)
      (ix.intervalIntegrable.add intervalIntegrable_const) (fun t ht => ?_)
    have er : c * area m (T/c) (t/c) = area m T t := by
      unfold area
      field_simp
    rw [gap, Em.shift_origin, ← div_eq_inv_mul, ref _ (div_nonneg ht.1 hc.le)
      (div_le_div_of_nonneg_right ht.2 hc.le),
      gap, Em.shift_origin, mul_sub, er, hlen]
    linarith only [press t ht.1 ht.2]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left
      (fun u => gap y (shift 0 u)) (inv_ne_zero hc.ne'),
    mul_zero, ← div_eq_inv_mul, inv_inv, smul_eq_mul,
    intervalIntegral.integral_add ix.intervalIntegrable intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at bound
  have h := sqGap_sub_shift y 0 (T / c)
  have hy : y ≤ shift 0 (T/c) := by rwa [Em.shift_origin]
  rw [sqGap_of_le hy] at h
  rw [← Em.state_zero, Em.dist_state, mul_pow, BTMetric.dist_sq, sqGap_of_le lo, add_zero,
    BTMetric.dist_sq]
  linear_combination
    c^2 * h + 2 * bound - sqGap_sub_shift x 0 T +
      sqGap_nonneg 0 x + sqGap_nonneg x (shift 0 T)

variable [EmAtlasTheorem] {V : Type} {n : V → ℝ} (L : Loom n)
  {c : ℝ} {v : Bool → V} {X : plan.rows}

structure Powered
    (y : (i : Bool) → Em (L.world.loc (v i)) (plan.label X))
    (x : Em L.world.gen (plan.label X)) (c T E : ℝ) : Prop where
  opt : L.world.minimizer (targets v c) (fun i => (y i).state) = x.state
  deficit (i) : (c * dist (y i).state 0)^2 - dist x 0 ^ 2 ≤ 2 * T * E

variable {L} {y Y : (i : Bool) → Em (L.world.loc (v i)) (plan.label X)}
  {x z : Em L.world.gen (plan.label X)} {m T E T' E' : ℝ}

lemma powered (hc : 0 < c) (hv : (targets v c).Valid n) (hT : 0 < T)
    (lo : ∀ i, 0 ≤ y i) (hi : ∀ i, y i ≤ .c _ _ (T / c))
    (ref : ∀ i t, 0 ≤ t → t ≤ T/c → rk (y i ⊓ .c _ _ t) = area m (T/c) t)
    (opt : L.world.minimizer (targets v c) (fun i => (y i).state) = x.state)
    (press : ∀ t, 0 ≤ t → t ≤ T → rk (x ⊓ .c _ _ t) ≤ area m T t + E) :
    Powered L y x c T E := by
  refine ⟨opt, fun i => energy_deficit hc hT x (y i) (lo i) (hi i) (ref i) ?_ press⟩
  have e (i) : rk (y i) = area m (T/c) (T/c) := by
    rw [← ref i _ (by positivity) le_rfl, inf_eq_left.mpr (hi i)]
  change lon x.state = _
  rw [← opt, L.world.lon_minimizer hv]
  change ∑ i : Bool, c / 2 * rk (y i) = _
  rw [Fintype.sum_bool, e, e, e]
  ring

lemma Powered.step [AtlasTheorem] [RecognitionAPI.{0}]
    (h : Powered L y x c T E) (k : Powered L Y z c T' E')
    (hc : 0 < c) (hv : (targets v c).Valid n)
    (ray : ∀ i, interp 0 (Y i).state (1/512) = (y i).state)
    (s : ℝ) (hs : 0 ≤ s) :
    (448 * s)^2 * gap ((L.indicators.pack x).ge s) ((L.indicators.pack z).ge (64*s)) ≤
      1022 * T' * E' := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => dist (Y i).state 0) Finset.univ_nonempty
  let d := dist (Y i).state 0
  have vs (w : L.world.Refs (targets v c) (plan.label X).lab) (a : ℝ)
      (ha : ∀ j, dist (y j).state (w j) ≤ a) :
      dist x.state (L.world.minimizer (targets v c) w) ≤ c * a := by
    rw [← h.opt]
    refine (L.world.dist_minimizer_le hv _ _).trans ?_
    change ∑ j : Bool, c/2 * dist (y j).state (w j) ≤ _
    rw [Fintype.sum_bool]
    linear_combination c/2 * ha true + c/2 * ha false
  have hx : dist x 0 ≤ c * d / 512 := by
    rw [← Em.dist_state, Em.state_zero,
      ← L.world.minimizer_zero (targets v c), mul_div_assoc]
    apply vs
    intro j
    rw [← ray, dist_interp_left _ _ (by norm_num) (by norm_num), dist_comm]
    linear_combination hi j (Finset.mem_univ _) / 512
  have hd : dist x z ≤ 511/512 * (c * d) := by
    rw [← Em.dist_state, ← k.opt, mul_left_comm _ c]
    apply vs
    intro j
    rw [← ray, dist_interp_right _ _ (by norm_num) (by norm_num), dist_comm]
    linear_combination 511/512 * hi j (Finset.mem_univ _)
  have motion : dist (dilate 512 x) z ^ 2 ≤ 1022 * T' * E' := by
    refine (cone x z _ hx hd).trans ?_
    linear_combination 511 * k.deficit i
  have base := gap_energy (L.indicators.pack (dilate 512 x)) (L.indicators.pack z)
    (by linarith only [hs] : 64*s ≤ 512*s)
  rw [L.indicators.dist_pack, L.indicators.pack_dilate] at base
  change _ * gap ((L.indicators.pack x).toScore.scale 512 |>.ge (512*s)) _ ≤ _ at base
  rw [Score.ge_scale _ (by norm_num), mul_div_cancel_left₀ _ (by norm_num),
      ← sub_mul, show (512:ℝ) - 64 = 448 from by norm_num] at base
  exact base.trans motion

end OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Pressure
