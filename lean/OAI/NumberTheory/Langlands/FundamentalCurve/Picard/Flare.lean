module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Picard.Lens
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.SampleMeasure
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnGerm.GermBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnWindow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.KernelCore

/-!
# Flare vanishes along return germs. Sensors give split trajectories.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Picard

open ArithmeticIntersections Sensors _root_.MeasureTheory TimeGroup _root_.Filter Topology

variable {B : Base} {F : GField} [B.Regular] [B.R.Grouping] [B.R.GroupingEval]
  (f : Family B F)

def spark (z : Z F) (l : ℝ) (q : PPoint B.P) := flare f z l q.2

lemma spark_integrable (z : Z F) (l : ℝ) (W) :
    Integrable (spark f z l) ((branch B F).weight W) := by
  have h : Measurable (spark f z l) := by
    intro s hs
    exact measurableSet_sigma.mpr fun p => (flare_cont (p := p) f z l).measurable hs
  refine integrable_finsetSum_measure.mpr fun p _ =>
    Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
  refine (integrable_map_measure h.aestronglyMeasurable (measurable_sigmaMk p).aemeasurable).mpr ?_
  have hi : Integrable (flare f z l) ((B.prime p).law.restrict ((branch B F).sel p)) :=
    (flare_cont ..).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact hi

variable {f} {c : Additive (PicZero F)} {C l : ℝ}

private lemma stir (r : Lens B) (hf : f.Valid c C)
    (z : Z F) (hl : l ∈ Set.Ioc (0 : ℝ) 1)
    (W : Finset Nat.Primes) {j t d : ℝ} (hj : C ≤ j) (ht : 0 < t) (hd : 0 ≤ d)
    (hw : ∀ p ∈ W, logPrime p ∈ Set.Icc j (2 * j) ∧ deltaPrime p ≤ d) :
    (∫ q, spark f z l q ∂(branch B F).weight W) -
        ((branch B F).weight W).real Set.univ * t ≤ d * (C / t ^ 15) := by
  classical
  have hi := spark_integrable f z l W
  rw [← smul_eq_mul, ← integral_const, ← integral_sub hi (integrable_const _),
    Sample.integral_weight _ (f := fun a => spark f z l a - t) (hi.sub (integrable_const _))]
  have bound := hf.power z (W.biUnion (crown B F)) (fun _ => 1) hj hl (by
    intro w hw'
    obtain ⟨p, hp, hc⟩ := Finset.mem_biUnion.mp hw'
    obtain ⟨rfl, -, hq⟩ := (crown_iff w).mp hc
    rw [hq]
    exact ⟨rfl, (hw _ hp).1⟩)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right bound (pow_nonneg ht.le _)) hd)
  rw [Finset.sum_div, Finset.sum_biUnion, Finset.mul_sum]
  · refine Finset.sum_le_sum fun p hp => ?_
    refine le_trans (mul_le_mul_of_nonneg_left (r.flare_cost f z hl.1 ht)
      (deltaPrime_positive p).le) ?_
    exact mul_le_mul_of_nonneg_right (hw p hp).2
      (Finset.sum_nonneg fun _ _ => by positivity)
  · intro p _ q _ hne
    exact Finset.disjoint_left.mpr fun w hp hq =>
      hne (((crown_iff w).mp hp).1.symm.trans ((crown_iff w).mp hq).1)

omit [B.Regular] [B.R.Grouping] [B.R.GroupingEval] in
lemma Lens.spark_nonneg (r : Lens B) (f : Family B F) (z l q) :
    0 ≤ spark f z l q :=
  r.glare_nonneg ..

lemma spark_fades (r : Lens B) (hf : f.Valid c C) (hC : 0 < C)
    (z : ℝ → Z F) (hl : l ∈ Set.Ioc (0 : ℝ) 1)
    {K : Set ℝ} (hk : IsCompact K)
    (hm : ∃ M, 0 < M ∧ ∀ᶠ n in atTop,
      ((branch B F).weight (returnWindow n K)).real Set.univ ≤ M) :
    Tendsto (fun n => ∫ q, spark f (z n) l q ∂(branch B F).weight (returnWindow n K))
      atTop (𝓝 0) := by
  obtain ⟨M, hM, hm⟩ := hm
  obtain ⟨a, ha⟩ := hk.bddBelow
  obtain ⟨b, hb⟩ := hk.bddAbove
  refine tendsto_order.mpr ⟨fun x hx => .of_forall fun _ =>
    hx.trans_le (integral_nonneg (r.spark_nonneg _ _ _)), fun x hx => ?_⟩
  obtain ⟨t, ht, tx⟩ := exists_between (show 0 < x / 2 / M by positivity)
  obtain ⟨d, hd, dx⟩ := exists_between (show 0 < x / 2 / (C / t ^ 15) by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).eventually (gt_mem_nhds hd))
  filter_upwards [hm, eventually_ge_atTop (C-a), eventually_ge_atTop (b-2*a),
    eventually_ge_atTop (N-a)] with n hn hca hba hna
  have h := stir r hf (z n) hl (returnWindow n K) (sub_le_iff_le_add.mp hca) ht hd.le (by
    intro p hp
    have inK := (mem_returnWindow hk.bddAbove).mp hp
    refine ⟨⟨by linarith [ha inK], by linarith [hb inK]⟩, ?_⟩
    have e : Real.exp (logPrime p) = p := Real.exp_log (by exact_mod_cast p.property.pos)
    have h : logPrime p ^ 1 * Real.exp (-logPrime p) < d :=
      hN _ (by linarith [ha inK])
    rw [pow_one, Real.exp_neg, e, ← div_eq_mul_inv] at h
    exact h.le)
  linarith [(lt_div_iff₀ hM).mp tx, (lt_div_iff₀ (by positivity)).mp dx,
    mul_le_mul_of_nonneg_right hn ht.le]

def after (f : Family B F) (x : TimeGroup (PicZero F)) : f.register.Cut :=
  f.base (x.1.toAdd, Additive.ofMul x.2)

omit [B.Regular] [B.R.Grouping] [B.R.GroupingEval] in
lemma after_continuous (hf : f.Valid c C) : Continuous (after f) := by
  have h : Continuous f.base := by
    refine continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr fun ε hε => ?_
    have t : Tendsto (fun y => y - x) (𝓝 x) (𝓝 0) := by
      simpa using (show Tendsto id (𝓝 x) (𝓝 x) from tendsto_id).sub_const x
    filter_upwards [t.eventually (hf.cont ε hε)] with y hy
    simpa using hy x
  exact h

/- To compare the two directed limits, a bound by one and the same error. -/
omit [B.Regular] [B.R.Grouping] [B.R.GroupingEval] in
private lemma compare (r : Lens B) (γ : ReturnGerm B.P)
    (A : B.R.Bundle) (b : ℝ) (X Y : ℝ → A.Cut)
    {e : PIndex B.P → ℝ} {M : ℝ} (he : Tendsto e γ.filter (𝓝 M))
    (h : ∀ᶠ i in γ.filter, rays A i.2.2 (b * deltaPrime i.2.1)
      (X i.1) (Y i.1) / deltaPrime i.2.1 ≤ e i) :
    γ.distance A b X Y ≤ M + M := by
  let l (x y : ℝ → A.Cut) (i : PIndex B.P) :=
    ray A i.2.2 (b * deltaPrime i.2.1) (x i.1) (y i.1) / deltaPrime i.2.1
  have hn x y i : 0 ≤ l x y i :=
    div_nonneg (r.nonneg ..) (deltaPrime_positive _).le
  have hub : ∀ᶠ i in γ.filter, l X Y i + l Y X i ≤ e i :=
    h.mono fun i hi => by unfold l; rwa [ ← add_div]
  have up x y (he' : ∀ᶠ i in γ.filter, l x y i ≤ e i) :
      γ.directed A b x y ≤ M := by
    change γ.lim (l x y) ≤ M
    refine le_of_tendsto_of_tendsto (γ.tendsto_lim_of_compact
      (K := Set.Icc 0 (M+1)) isCompact_Icc ?_) he he'
    filter_upwards [he', he.eventually (ge_mem_nhds (lt_add_one M))] with i hi hi'
    exact ⟨hn .., hi.trans hi'⟩
  exact add_le_add
    (up X Y (hub.mono fun i hi => (le_add_of_nonneg_right (hn ..)).trans hi))
    (up Y X (hub.mono fun i hi => (le_add_of_nonneg_left (hn ..)).trans hi))

private lemma merge (r : Lens B) (hf : f.Valid c C)
    (z y : TimeGroup (PicZero F)) {b : ℝ} (hb : 0 < b)
    (i : PIndex B.P) (hi : i.2 ∈ (branch B F).event)
    (hl : l ∈ Set.Ioc (0 : ℝ) 1) :
    let x := y * tauBack i.1
    let u := y * (branch B F).theta i
    b ≤ l * (scale u / 8) →
    rays f.register i.2.2 (b * deltaPrime i.2.1)
      (after f z) (after f x) / deltaPrime i.2.1 ≤
      b * dist (after f z) (after f u) +
        (spark f x l i.2 * (scale u / 8) + b * (2 * (C * l))) := by
  intro x u h
  let p := i.2.1
  let e := i.2.2
  let w := B.sector p e F
  let x' : Z F := x
  let u' : Z F := u
  have hw : w ∈ crown B F p := (crown_sel e).mpr hi
  have q : w.q = p := by rw [((crown_iff w).mp hw).2.2, ((crown_iff w).mp hw).1]
  have g : x' + Δ w = u' := by
    apply Prod.ext
    · change y.1.toAdd + -i.1 + Real.log w.q = y.1.toAdd + (logPrime p - i.1)
      rw [q, logPrime]
      ring
    · change y.2 * 1 * PicZero.prime w = y.2 * PicZero.prime w
      rw [mul_one]
  have t : time x' w = scale u / 8 * deltaPrime p := by
    have hp : 0 < (p : ℝ) := by exact_mod_cast p.property.pos
    change Real.exp x'.1 * Real.log w.q / 8 =
      Real.exp u'.1 / 8 * (Real.log p / p)
    rw [← g, Prod.fst_add, Real.exp_add]
    simp only [Δ, q, Real.exp_log hp]
    field_simp
  have hp := deltaPrime_positive p
  rw [div_le_iff₀ hp]
  refine (r.tri _ _ _ _ (after f u) _).trans ?_
  rw [rays_symm _ _ _ (after f u)]
  have low := r.rays_glare x' w 1 hf (Set.Ioc_subset_Icc_self hl) e
    (mul_pos hb hp) (by rw [t, ← mul_assoc]; gcongr)
  rw [one_smul, g, t] at low
  refine (add_le_add (r.le _ _ _ _ (mul_pos hb hp)) low).trans ?_
  change _ + (spark f x l i.2 * _ + _) ≤ _
  change (b * deltaPrime p) * _ + _ ≤ _ * deltaPrime p
  ring_nf
  exact le_rfl

lemma split_family (r : Lens B) (hf : f.Valid c C) (hC : 0 < C)
    (fades : ∀ (γ : ReturnGerm B.P), γ.Selected (branch B F) →
      ∀ (z : ℝ → Z F) {l : ℝ}, l ∈ Set.Ioc (0 : ℝ) 1 →
        Tendsto (fun i => spark f (z i.1) l i.2) γ.filter (𝓝 0)) :
    (branch B F).IsCoreFamily f.register (after f) where
  neutral := hf.neutral
  visible z := (hf.rational z (show 0 ∈ Set.Icc (0 : ℝ) 1 by simp)).visible
  continuous := after_continuous hf
  cheap z ε hε := by
    have t : Tendsto (fun n => C * Real.exp (z.1.toAdd + -n)) atTop (𝓝 0) := by
      simpa [Real.exp_add] using
        (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul
          (Real.exp z.1.toAdd)).const_mul C
    filter_upwards [t.eventually (ge_mem_nhds hε)] with n hn
    refine ⟨_, (dist_self _).trans_le hε.le, ?_⟩
    have neg : ((0 - ε : ℝ) : EReal) ≤ -(C * Real.exp (z.1.toAdd + -n) : ℝ) := by
      rw [zero_sub, ← EReal.coe_neg, EReal.coe_le_coe_iff]
      exact neg_le_neg hn
    have bound := (hf.degree_bound (z * tauBack n) (show 0 ∈ Set.Icc (0 : ℝ) 1 by simp)).1
    exact le_trans neg bound
  matching := by
    intro ε hε
    obtain ⟨l, hl, hle⟩ := exists_between (show 0 < min 1 (ε / (4*C)) by positivity)
    rw [lt_min_iff, lt_div_iff₀ (by positivity)] at hle
    have hl' : l ∈ Set.Ioc (0 : ℝ) 1 := ⟨hl, hle.1.le⟩
    refine ⟨l / 16, by positivity, fun z γ sel b hb hb' => ?_⟩
    let y := z * (γ.theta (branch B F))⁻¹
    let x (n : ℝ) : Z F := y * tauBack n
    let u i := y * (branch B F).theta i
    have tu : Tendsto u γ.filter (𝓝 z) := by
      simpa [u, y] using (γ.tendsto_theta (branch B F)).const_mul y
    have ts : Tendsto (fun i => scale (u i) / 8) γ.filter (𝓝 (scale z / 8)) :=
      (continuous_scale.continuousAt.tendsto.comp tu).div_const _
    have td : Tendsto (fun i => dist (after f z) (after f (u i))) γ.filter (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := after f z)).dist
        ((after_continuous hf).continuousAt.tendsto.comp tu)
    refine (compare r γ _ b _ _ ((td.const_mul b).add
      (((fades γ sel x hl').mul ts).add_const (b * (2 * (C * l))))) ?_).trans ?_
    · have h : b < l * (scale z / 8) := by linarith
      filter_upwards [sel, (ts.const_mul l).eventually (le_mem_nhds h)] with i hi hi'
      exact merge r hf z y hb i hi hl' hi'
    · linarith [mul_le_mul_of_nonneg_left hle.2.le hb.le]

end OAI.NumberTheory.Langlands.FundamentalCurve.Picard
