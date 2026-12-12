module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.BrownianMotion
import Mathlib.Probability.Distributions.Gaussian.Fernique
import OAI.Analysis.Harmonic.Composition

/-!
# Brownian exit

The stopped value has harmonic-measure distribution. We show the
mean-value property at exit by coupling with a discrete clipped
Gaussian walk (small increments in interior; freeze near any boundary).
Rotational invariance of each increment, jointly with the walk's
past, gives preservation of expectation for harmonic functions. Mesh
sizes going to zero fast enough by continuity on large compact sets
mean we will not need even quantitative Gaussian tails.
-/

open Filter Set Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Wiener

variable {P : Measure Axis} {z : ℂ} {s : Set ℂ}

section Paths

public lemma joint (z : ℂ) : Continuous (Function.uncurry (move z)) := by
  unfold Function.uncurry move
  change Continuous fun a : Paths × ℝ≥0 => z + Complex.equivRealProdCLM.symm (a.1.1 a.2, a.1.2 a.2)
  fun_prop

public lemma move_c (z : ℂ) (ω) : Continuous (move z ω) :=
  (joint z).comp (continuous_const.prodMk continuous_id)

public lemma least (hs : IsOpen s) {ω : Paths} (he : ∃ t, move z ω t ∉ s) :
    IsLeast {t | move z ω t ∉ s} (stop s z ω) :=
  ⟨(hs.isClosed_compl.preimage (move_c _ _)).csInf_mem he (OrderBot.bddBelow _),
    fun _ => csInf_le (OrderBot.bddBelow _)⟩

lemma compact_time (t : ℝ≥0) : IsCompact (Iic t) := by
  rw [← Icc_bot]
  exact isCompact_Icc

public lemma maximum_greatest (s : Set ℂ) (z : ℂ) (ω : Paths) :
    IsGreatest ((fun t => dist (move z ω t) z) '' Iic (stop s z ω)) (maximum s z ω) :=
  ((compact_time _).image ((move_c _ _).dist continuous_const)).isGreatest_sSup
    (nonempty_Iic.image _)

public lemma by_meas (hs : IsOpen s) (z : ℂ) (t : ℝ≥0) :
    MeasurableSet {ω | ∃ u ≤ t, move z ω u ∉ s} := by
  have h : IsOpen {ω | MapsTo (move z ω) (Iic t) s} :=
    (ContinuousMap.isOpen_setOfPred_mapsTo (compact_time t) hs).preimage
      (ContinuousMap.continuous (ContinuousMap.curry (⟨_, joint z⟩ : C(Paths × ℝ≥0, ℂ))))
  convert h.measurableSet.compl using 1
  ext
  simp [MapsTo]

public lemma leaves_meas (hs : IsOpen s) (z : ℂ) :
    MeasurableSet {ω | ∃ u, move z ω u ∉ s} := by
  convert MeasurableSet.iUnion (fun n : ℕ => by_meas hs z n) using 1
  ext
  simp [exists_comm (α := ℕ), exists_and_right, exists_nat_ge]

public lemma by_iff (hs : IsOpen s) {ω : Paths} {t : ℝ≥0} :
    (∃ u ≤ t, move z ω u ∉ s) ↔ (∃ u, move z ω u ∉ s) ∧ stop s z ω ≤ t := by
  constructor
  · rintro ⟨u, h, g⟩
    exact ⟨⟨u, g⟩, ((least hs ⟨u, g⟩).2 g).trans h⟩
  · rintro ⟨e, h⟩
    exact ⟨_, h, (least hs e).1⟩

public lemma stop_m (hs : IsOpen s) (z : ℂ) : Measurable (stop s z) := by
  refine measurable_of_Iic fun t => ?_
  convert ((leaves_meas hs z).compl.union (by_meas hs z t)) using 1
  ext ω
  simp only [mem_preimage, mem_Iic, mem_union, mem_compl_iff, mem_ofPred_eq, by_iff hs]
  by_cases h : ∃ u, move z ω u ∉ s
  · simp [h]
  · have e : {u | move z ω u ∉ s} = ∅ := not_nonempty_iff_eq_empty.mp h
    simp [h, stop, e]

public lemma landing_m (hs : IsOpen s) (z : ℂ) : Measurable (landing s z) :=
  (joint z).measurable.comp (measurable_id.prodMk (stop_m hs z))

public lemma maximum_m (hs : IsOpen s) (z : ℂ) : Measurable (maximum s z) := by
  refine measurable_of_Ici fun R => ?_
  have hb : IsOpen (ball z R) := isOpen_ball
  convert ((leaves_meas hb z).inter
    (measurableSet_le (stop_m hb z) (stop_m hs z))) using 1
  ext ω
  simp only [mem_preimage, mem_Ici, mem_inter_iff, mem_ofPred_eq, ← by_iff hb]
  have g := maximum_greatest s z ω
  obtain ⟨u, h, e⟩ := g.1
  exact ⟨fun l => ⟨u, h, not_lt.mpr (l.trans e.ge)⟩, by
    rintro ⟨v, l, d⟩
    exact (not_lt.mp (mt mem_ball.mpr d)).trans (g.2 ⟨v, l, rfl⟩)⟩

public lemma Law.starts (h : Law P) (z : ℂ) : ∀ᵐ ω ∂P.prod P, move z ω 0 = z := by
  have := h.prob
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae
      h.process.eval_zero_ae_eq_zero,
    measurePreserving_snd.quasiMeasurePreserving.ae h.process.eval_zero_ae_eq_zero]
    with ω h₁ h₂
  simp [move, h₁, h₂]
  rfl

public lemma Law.leaves (h : Law P) (hb : Bornology.IsBounded s) (z : ℂ) :
    ∀ᵐ ω ∂P.prod P, ∃ t, move z ω t ∉ s := by
  have := h.prob
  have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  obtain ⟨R, hR⟩ := hb.subset_ball z
  rw [ae_iff]
  simp only [not_exists, not_not]
  by_contra ne
  obtain ⟨U, hU, hu, cost⟩ := Set.exists_isOpen_lt_of_lt (μ := gaussianReal 0 1) {0} _
    (by rw [measure_singleton]; exact pos_iff_ne_zero.mpr ne)
  obtain ⟨r, rp, hr⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds (hU rfl))
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, R/r < √(t : ℝ) :=
    (Real.tendsto_sqrt_atTop.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)).eventually
      (eventually_gt_atTop (R/r)) |>.exists
  apply cost.not_ge
  have g := (h.process.hasLaw_eval t).comp (measurePreserving_fst (ν := P)).hasLaw
  calc
    _ ≤ (P.prod P) {ω | ω.1 t ∈ ball 0 R} := by
      refine measure_mono fun ω hw => ?_
      rw [mem_ofPred_eq, mem_ball, Real.dist_0_eq_abs]
      have hh := mem_ball.mp (hR (hw t))
      rw [dist_eq_norm, move, add_sub_cancel_left] at hh
      exact (Complex.abs_re_le_norm _).trans_lt hh
    _ = gaussianReal 0 t (ball 0 R) := g.measure_eq (p := fun x => x ∈ ball 0 R) measurableSet_ball
    _ ≤ _ := by
      rw [← scaled, Measure.map_apply (by fun_prop) measurableSet_ball]
      refine measure_mono fun x hx => hr ?_
      rw [mem_preimage, mem_ball, dist_zero_right, norm_mul,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hx
      exact mem_ball_zero_iff.mpr <| lt_of_mul_lt_mul_left
        (hx.trans ((div_lt_iff₀ rp).mp ht)) (Real.sqrt_nonneg _)

public lemma shore (hs : IsOpen s) (hz : z ∈ s)
    {ω : Paths} (starts : move z ω 0 = z) (he : ∃ t, move z ω t ∉ s) :
    landing s z ω ∈ frontier s := by
  rw [hs.frontier_eq]
  have l := least hs he
  refine ⟨?_, l.1⟩
  have pos : 0 < stop s z ω := pos_of_ne_zero fun e =>
    l.1 (by rw [e, starts]; exact hz)
  have m : MapsTo (move z ω) (Iio (stop s z ω)) s := fun t ht =>
    by_contradiction fun h => (l.2 h).not_gt ht
  exact m.closure (move_c _ _) (by rw [closure_Iio' (a := stop s z ω) ⟨0, pos⟩]; exact self_mem_Iic)

end Paths

section Past

abbrev Track := ℝ≥0 → ℝ
abbrev Tracks := Track × Track

def cap (t : ℝ≥0) (x : Axis) : Track := fun u => x (min u t)

def inc (t h : ℝ≥0) (x : Axis) := x (t+h) - x t

lemma Law.slice (hP : Law P) (t h : ℝ≥0) :
    MeasurePreserving (fun x => (cap t x, inc t h x)) P
      ((P.map (cap t)).prod (gaussianReal 0 h)) := by
  have := hP.prob
  have a : Measurable (cap t) :=
    Measurable.of_eval fun _ => (continuous_eval_const _).measurable
  have b : Measurable (inc t h) := by unfold inc; apply Continuous.measurable; fun_prop
  have indep : IndepFun (cap t) (inc t h) P :=
    (hP.process.indepFun_shift t).symm.comp
      (Measurable.of_eval
        (f := fun (x : Iic t → ℝ) (u : ℝ≥0) => x ⟨_, min_le_right u t⟩) fun _ => measurable_pi_apply _)
      (measurable_pi_apply h)
  refine ⟨a.prodMk b, (indep.map_prod_eq_prod_map_map a.aemeasurable b.aemeasurable).trans ?_⟩
  exact congrArg _ ((hP.process.shift t).hasLaw_eval h).map_eq

lemma flip {A B : Type} [MeasurableSpace A] [MeasurableSpace B] (μ : Measure A) (ν : Measure B)
    [SFinite μ] [SFinite ν] :
    MeasurePreserving (fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((μ.prod ν).prod (μ.prod ν)) ((μ.prod μ).prod (ν.prod ν)) := by
  have m := (measurePreserving_prodAssoc μ ν ν).comp
    ((Measure.measurePreserving_swap.prod (.id ν)).comp
      ((measurePreserving_prodAssoc ν μ ν).symm _))
  exact ((measurePreserving_prodAssoc μ μ (ν.prod ν)).symm _).comp
    (((MeasurePreserving.id μ).prod m).comp (measurePreserving_prodAssoc μ ν _))

def takePast (t : ℝ≥0) : Paths → Tracks := Prod.map (cap t) (cap t)

def step (t h : ℝ≥0) (ω : Paths) : ℂ := ⟨inc t h ω.1, inc t h ω.2⟩

-- Rotating next increment doesn't change joint law.
lemma Law.invariant (hP : Law P) (t h : ℝ≥0) (u : Circle) :
    (P.prod P).map (fun ω => (takePast t ω, step t h ω * (u : ℂ))) =
    (P.prod P).map (fun ω => (takePast t ω, step t h ω)) := by
  have := hP.prob
  let μ := P.map (cap t)
  let ν := gaussianReal 0 h
  have m := (flip μ ν).comp ((hP.slice t h).prod (hP.slice t h))
  let F (p : Tracks × (ℝ × ℝ)) := (p.1, Complex.equivRealProdCLM.symm p.2)
  have fm : Measurable F :=
    measurable_fst.prodMk (Complex.equivRealProdCLM.symm.continuous.measurable.comp measurable_snd)
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  have rot : MeasurePreserving (ContinuousLinearMap.rotation (-θ)) (ν.prod ν) (ν.prod ν) :=
    ⟨by fun_prop, IsGaussian.map_rotation_eq_self integral_id_gaussianReal _⟩
  have mp : MeasurePreserving F ((μ.prod μ).prod (ν.prod ν)) (Measure.map F _) :=
    ⟨fm, rfl⟩
  refine Eq.trans ?_ (mp.comp m).map_eq.symm
  refine Eq.trans ?_ (mp.comp (((MeasurePreserving.id _).prod rot).comp m)).map_eq
  congr 1
  funext ω
  refine Prod.ext rfl ?_
  let x := inc t h ω.1
  let y := inc t h ω.2
  change Complex.mk x y * (Circle.exp θ : ℂ) =
    Complex.equivRealProdCLM.symm (ContinuousLinearMap.rotation (-θ) (x, y))
  rw [ContinuousLinearMap.rotation_apply, Circle.coe_exp]
  apply Complex.ext <;> simp <;> ring

end Past

section Jog

open OAI.Analysis.Harmonic

-- A walk with the same increments as Brownian motion at the mesh points,
-- except: ignore increments larger than r, and freeze once we're within r
-- of the boundary.
open Classical in
def advance (s : Set ℂ) (r : ℝ) (p d : ℂ) :=
  if r < infDist p sᶜ ∧ ‖d‖ ≤ r then p + d else p

variable (r : ℝ) {f : ℂ → ℝ}

lemma advance_m (s : Set ℂ) : Measurable (Function.uncurry (advance s r)) :=
  Measurable.ite
    ((measurableSet_lt measurable_const
      ((continuous_infDist_pt _).measurable.comp measurable_fst)).inter
      (measurableSet_le measurable_snd.norm measurable_const))
    (measurable_fst.add measurable_snd) measurable_fst

lemma shift_mem {p d : ℂ} (h : ‖d‖ < infDist p sᶜ) : p+d ∈ s :=
  by_contradiction fun hn => h.not_ge (by
    simpa using infDist_le_dist_of_mem (x := p) (show p+d ∈ sᶜ from hn))

lemma advance_mem {p : ℂ} (hp : p ∈ s) (d : ℂ) : advance s r p d ∈ s := by
  unfold advance
  split_ifs with h
  · exact shift_mem (h.2.trans_lt h.1)
  · exact hp

lemma advance_mean (hf : OAI.Analysis.Harmonic.Subharmonic f s) (p d : ℂ) :
    f p ≤ ∫ u : Circle, f (advance s r p (d * u)) ∂OAI.Analysis.Harmonic.circleMeasure := by
  simp only [advance, norm_mul, Circle.norm_coe, mul_one]
  split_ifs with h
  · have hh := hf.comp_analytic (s := closedBall 0 1) (φ := fun x => p + d*x)
      (fun _ _ => analyticAt_const.add (analyticAt_const.mul analyticAt_id))
      (fun x hx => shift_mem (by
        rw [norm_mul]
        exact lt_of_le_of_lt
          (mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp hx))
          (h.2.trans_lt h.1)))
    simpa [OAI.Analysis.Harmonic.avg_eq_integral_one] using hh.le_avg one_pos
  · simp

def tracks : Paths → Tracks := fun ω => (ω.1, ω.2)

def stride (t h : ℝ≥0) (x : Tracks) : ℂ := ⟨x.1 (t+h) - x.1 t, x.2 (t+h) - x.2 t⟩

lemma stride_m (t h : ℝ≥0) : Measurable (stride t h) := by
  change Measurable (fun x : Tracks =>
    Complex.equivRealProdCLM.symm (x.1 (t+h) - x.1 t, x.2 (t+h) - x.2 t))
  fun_prop

def jog (s : Set ℂ) (r : ℝ) (h : ℝ≥0) (z : ℂ) : ℕ → Tracks → ℂ
  | 0, _ => z
  | k+1, x => advance s r (jog s r h z k x) (stride (k*h) h x)

variable (h : ℝ≥0)

lemma jog_m (k : ℕ) : Measurable (jog s r h z k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    simp only [show jog s r h z (k+1) =
      Function.uncurry (advance s r) ∘ (fun x => (jog s r h z k x, stride (k*h) h x)) from
        funext fun x => by rw [jog]; rfl]
    exact (advance_m r s).comp (ih.prodMk (stride_m (k*h) h))

lemma jog_mem (hz : z ∈ s) (x : Tracks) (k : ℕ) : jog s r h z k x ∈ s := by
  induction k with
  | zero => exact hz
  | succ _ ih => exact advance_mem _ ih _

lemma past_jog (k : ℕ) (ω : Paths) {t : ℝ≥0} (ht : k*h ≤ t) :
    jog s r h z k (takePast t ω) = jog s r h z k (tracks ω) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at ht
    have ht' := le_of_add_le_left ht
    rw [jog, jog, ih ht']
    congr 1
    simp [takePast, stride, cap, tracks, ht, ht']

lemma tracks_m : Measurable tracks :=
  have m : Measurable (fun f : Axis => (f : Track)) :=
    Measurable.of_eval fun _ => (continuous_eval_const _).measurable
  (m.comp measurable_fst).prodMk (m.comp measurable_snd)
lemma advance_proc {Ω : Type} [MeasurableSpace Ω] {a d : Ω → ℂ}
    (ma : Measurable a) (md : Measurable d) :
    Measurable (fun ω => advance s r (a ω) (d ω)) := by
  change Measurable (Function.uncurry (advance s r) ∘ fun ω => (a ω, d ω))
  exact (advance_m r s).comp (ma.prodMk md)

lemma pair_m (t h : ℝ≥0) (u : ℂ) :
    Measurable (fun ω => (takePast t ω, step t h ω * u)) := by
  have a : Measurable (cap t) :=
    Measurable.of_eval fun _ => (continuous_eval_const _).measurable
  have b : Measurable (takePast t) := a.prodMap a
  have c : Measurable (step t h) := (stride_m _ _).comp tracks_m
  exact b.prodMk (c.mul_const u)

lemma jog_twist (hP : Law P) (m : Measurable f) (k : ℕ) (u : Circle) :
    ∫ ω, f (advance s r (jog s r h z k (tracks ω)) (step (k*h) h ω * u)) ∂P.prod P =
    ∫ ω, f (jog s r h z (k+1) (tracks ω)) ∂P.prod P := by
  let g (x : Tracks × ℂ) := f (advance s r (jog s r h z k x.1) x.2)
  have gm : Measurable g :=
    m.comp (advance_proc (s := s) r
      ((jog_m (s := s) (z := z) r h k).comp (measurable_fst (β := ℂ))) measurable_snd)
  have eq := congrArg (fun μ => ∫ x, g x ∂μ) (hP.invariant (k*h) h u)
  have m0 : Measurable (fun ω => (takePast (k*h) ω, step (k*h) h ω)) := by
    simpa using pair_m (k*h) h 1
  rw [integral_map (pair_m _ _ _).aemeasurable gm.aestronglyMeasurable,
      integral_map m0.aemeasurable gm.aestronglyMeasurable] at eq
  simp only [g, past_jog _ _ _ _ le_rfl] at eq
  simp only [jog]
  exact eq

lemma jog_mean (hP : Law P) (hf : OAI.Analysis.Harmonic.Subharmonic f s) (m : Measurable f)
    {M : ℝ} (bd : ∀ x, ‖f x‖ ≤ M) (k : ℕ) :
    f z ≤ ∫ ω, f (jog s r h z k (tracks ω)) ∂P.prod P := by
  have := hP.prob
  induction k with
  | zero => simp [jog]
  | succ k ih =>
    refine ih.trans ?_
    let a (ω : Paths) := jog s r h z k (tracks ω)
    let d := step (k*h) h
    let g (ω : Paths) (u : Circle) := f (advance s r (a ω) (d ω * u))
    have ma : Measurable a := (jog_m r h k).comp tracks_m
    have md : Measurable d := (stride_m _ _).comp tracks_m
    have ia := Integrable.of_bound (μ := P.prod P)
      (m.comp ma).aestronglyMeasurable M (ae_of_all _ (fun _ => bd _))
    have ig : Integrable (Function.uncurry g) ((P.prod P).prod OAI.Analysis.Harmonic.circleMeasure) := by
      refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) M
        (ae_of_all _ (fun _ => bd _))
      have u : Measurable (fun p : Paths × Circle => d p.1 * p.2) := by fun_prop
      exact m.comp (advance_proc (s := s) r (ma.comp measurable_fst) u)
    apply le_trans (integral_mono ia ig.integral_prod_left
      (fun ω => advance_mean r hf (a ω) (d ω)))
    apply (integral_integral_swap ig).le.trans
    have eq (u : Circle) : ∫ ω, g ω u ∂P.prod P = ∫ ω, f (jog s r h z (k+1) (tracks ω)) ∂P.prod P :=
      jog_twist (s := s) (z := z) r h hP m k u
    simp_rw [eq]
    simp

-- If motion is slow enough over the mesh intervals and the mesh is long
-- enough to include some actual hit, the final walk position will be one
-- of the actual path values up through that hit, within r of the boundary.
lemma couple (hz : z ∈ s)
    {ω : Paths} (start : move z ω 0 = z)
    {t : ℝ≥0} (hit : move z ω t ∉ s)
    (k : ℕ) (slow : ∀ u v, u ≤ v → v ≤ k*h → v ≤ u + h →
      dist (move z ω v) (move z ω u) ≤ r) :
    (k*h < t ∧ jog s r h z k (tracks ω) = move z ω (k*h)) ∨
    ∃ u ≤ t, jog s r h z k (tracks ω) = move z ω u ∧ infDist (move z ω u) sᶜ ≤ r := by
  induction k with
  | zero =>
    have pos : 0 < t := pos_of_ne_zero fun e => hit (by rw [e, start]; exact hz)
    left; simpa [jog, start]
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at slow ⊢
    rw [jog]
    obtain ⟨lt, eq⟩ | ⟨u, le, eq, near⟩ :=
      ih (fun u v huv hv => slow u v huv (hv.trans le_self_add))
    · rw [eq]
      by_cases near : infDist (move z ω (k*h)) sᶜ ≤ r
      · exact .inr ⟨_, lt.le, by simp [advance, near.not_gt], near⟩
      left
      constructor
      · by_contra! he
        apply near
        exact (infDist_le_dist_of_mem hit).trans (by
          rw [dist_comm]
          exact slow _ _ lt.le he he)
      · have d : stride (k*h) h (tracks ω) =
            move z ω (k*h+h) - move z ω (k*h) := by
          rw [move, move, add_sub_add_left_eq_sub]; rfl
        rw [advance, d, ite_eq_left ⟨not_le.mp near, by
          rw [← dist_eq_norm]
          exact slow _ _ le_self_add le_rfl le_rfl⟩]
        abel
    · rw [eq]
      exact .inr ⟨u, le, by simp [advance, near.not_gt], near⟩

lemma grid (rp : 0 < r) (z : ℂ) (n : ℕ) {K : Set Paths} (hK : IsCompact K) :
    ∃ (k : ℕ) (h : ℝ≥0), k*h = n ∧
      ∀ ω ∈ K, ∀ u v, u ≤ v → v ≤ k*h → v ≤ u + h →
        dist (move z ω v) (move z ω u) ≤ r := by
  let lag (x : Paths × ℝ≥0 × ℝ≥0) := dist x.2.2 x.2.1
  let jump (x : Paths × ℝ≥0 × ℝ≥0) := dist (move z x.1 x.2.2) (move z x.1 x.2.1)
  have cl : Continuous lag := by unfold lag; fun_prop
  have cj : Continuous jump := ((joint z).comp (continuous_fst.prodMk continuous_snd.snd)).dist
    ((joint z).comp (continuous_fst.prodMk continuous_snd.fst))
  obtain ⟨δ, δp, hδ⟩ := ((hK.prod ((compact_time n).prod (compact_time n))).inter_right
    (isClosed_le continuous_const cj)).exists_forall_le' cl.continuousOn (a := 0)
    (by
      rintro ⟨ω, u, v⟩ ⟨-, j : r ≤ jump _⟩
      apply dist_pos.mpr
      change v ≠ u
      rintro rfl
      simp [jump, rp.not_ge] at j)
  obtain ⟨k, hk⟩ := exists_nat_gt ((n : ℝ)/δ)
  have kp : 0 < (k:ℝ) := lt_of_le_of_lt (by positivity) hk
  have kp' : 0 < k := by exact_mod_cast kp
  let h : ℝ≥0 := n / (k : ℝ≥0)
  have eq : k*h = n := mul_div_cancel₀ _ (by positivity)
  refine ⟨k, h, eq, fun ω hw u v hu hv gap => ?_⟩
  rw [eq] at hv
  by_contra! big
  have l : δ ≤ dist v u := hδ (ω, u, v) ⟨⟨hw, hu.trans hv, hv⟩, big.le⟩
  rw [← NNReal.coe_le_coe] at gap hu
  simp only [h, NNReal.coe_add, NNReal.coe_div, NNReal.coe_natCast] at gap
  rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu)] at l
  linarith only [l, gap, (show (n:ℝ)/k < δ from
    (div_lt_iff₀' kp).mpr ((div_lt_iff₀ δp).mp hk))]

lemma couple_seq (hs : IsOpen s) (hb : Bornology.IsBounded s) (hz : z ∈ s) (hP : Law P) :
    ∃ (r : ℕ → ℝ) (h : ℕ → ℝ≥0) (k : ℕ → ℕ), ∀ᵐ ω ∂P.prod P,
      Tendsto (fun n => jog s (r n) (h n) z (k n) (tracks ω))
        atTop (𝓝 (landing s z ω)) := by
  have := hP.prob
  obtain ⟨b, bp, bs⟩ := ENNReal.exists_pos_sum_of_countable ENNReal.top_ne_zero ℕ
  choose K _ kK cost using fun n =>
    MeasurableSet.univ.exists_isCompact_sdiff_lt (measure_ne_top (P.prod P) _)
      (ENNReal.coe_pos.mpr (bp n)).ne'
  let r (n : ℕ) : ℝ := 1 / (n+1 : ℝ)
  choose k h time slow using fun n => grid (r n) (by unfold r; positivity) z n (kK n)
  refine ⟨r, h, k, ?_⟩
  have c := (ENNReal.tsum_le_tsum (fun n => (cost n).le)).trans_lt bs
  filter_upwards [ae_eventually_notMem c.ne, hP.starts z, hP.leaves hb z] with ω ok start he
  let t := stop s z ω
  have l := least hs he
  change Tendsto _ _ (𝓝 (move z ω t))
  rw [_root_.tendsto_nhds]
  intro U op mem
  obtain ⟨a, ap, ha⟩ :=
    ((compact_time t).inter_right (op.isClosed_compl.preimage (move_c z ω))).exists_forall_le'
      ((continuous_infDist_pt sᶜ).comp (move_c z ω)).continuousOn (a := 0) (by
        rintro v ⟨hv, outside⟩
        refine (hs.isClosed_compl.notMem_iff_infDist_pos ⟨_, l.1⟩).mp fun out => ?_
        have : v = t := le_antisymm hv (l.2 out)
        exact outside (this ▸ mem))
  filter_upwards [ok,
      (tendsto_one_div_add_atTop_nhds_zero_nat).eventually (gt_mem_nhds ap),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t)] with n good small late
  obtain ⟨u, le, eq, near⟩ := (couple _ _ hz start l.1 _ (slow n ω
    (by_contradiction fun h => good ⟨mem_univ _, h⟩))).resolve_left fun b =>
      b.1.not_ge (by rw [time]; exact late)
  change jog _ _ _ _ _ _ ∈ U
  rw [eq]
  by_contra notin
  exact small.not_ge ((ha u ⟨le, notin⟩).trans near)

end Jog

open OAI.Analysis.Harmonic

public lemma Law.support (hP : Law P) (hs : IsOpen s) (hb : Bornology.IsBounded s) (hz : z ∈ s) :
    ∀ᵐ w ∂(P.prod P).map (landing s z), w ∈ frontier s := by
  rw [ae_map_iff (landing_m hs z).aemeasurable]; swap; · exact isClosed_frontier.measurableSet
  filter_upwards [hP.starts z, hP.leaves hb z] with ω a b using shore hs hz a b

public lemma Law.submean (hP : Law P) (hs : IsOpen s) (hb : Bornology.IsBounded s) (hz : z ∈ s)
    {f : ℂ → ℝ} (hf : ContinuousOn f (closure s)) (h : OAI.Analysis.Harmonic.Subharmonic f s) :
    f z ≤ ∫ w, f w ∂(P.prod P).map (landing s z) := by
  classical
  have := hP.prob
  let g := (closure s).piecewise f (fun _ => 0)
  have gm : Measurable g :=
    hf.measurable_piecewise continuousOn_const isClosed_closure.measurableSet
  have eq : EqOn g f (closure s) := fun _ => piecewise_eq_of_mem _ _ _
  have hc := hf.congr eq
  have hg := h.congr (eq.mono subset_closure)
  obtain ⟨M, bd⟩ := (hb.isCompact_closure.image_of_continuousOn hc).isBounded.exists_norm_le
  have gb (x) : ‖g x‖ ≤ max M 0 := by
    by_cases hx : x ∈ closure s
    · exact (bd _ ⟨x, hx, rfl⟩).trans (le_max_left ..)
    · simp [g, hx]
  have age : g =ᵐ[(P.prod P).map (landing s z)] f := by
    filter_upwards [hP.support hs hb hz] with w hw using eq hw.1
  rw [← eq (subset_closure hz), ← integral_congr_ae age,
    integral_map (landing_m hs z).aemeasurable gm.aestronglyMeasurable]
  obtain ⟨r, d, k, lim⟩ := couple_seq hs hb hz hP
  let F n (ω : Paths) := g (jog s (r n) (d n) z (k n) (tracks ω))
  have m n : Measurable (F n) := gm.comp ((jog_m (r n) (d n) (k n)).comp tracks_m)
  refine ge_of_tendsto' (tendsto_integral_of_dominated_convergence (fun _ => max M 0)
    (fun n => (m n).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ (fun _ => gb _)) ?_) (fun n => jog_mean _ _ hP hg gm gb _)
  filter_upwards [lim, hP.starts z, hP.leaves hb z] with ω a b c
  exact (hc _ (shore hs hz b c).1).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr
      ⟨a, .of_forall fun _ => subset_closure (jog_mem _ _ hz _ _)⟩)

public theorem Law.harmonic (hP : Law P)
    (hs : IsOpen s) (hb : Bornology.IsBounded s) (hz : z ∈ s) :
    HasLaw s z ((P.prod P).map (landing s z)) where
  prob := by
    have := hP.prob
    infer_instance
  support := hP.support hs hb hz
  mean hf h k := le_antisymm
    (by simpa [integral_neg] using hP.submean hs hb hz hf.neg k)
    (hP.submean hs hb hz hf h)

public theorem Law.exit_law [Perron] (hP : Law P)
    (hs : ExteriorBallDomain s) {f b} (he : Excursion s z f b) :
    (P.prod P).map (landing s z) = circleMeasure.map b := by
  by_cases hz : z ∈ s
  · exact Perron.unique hs (hP.harmonic hs.isOpen hs.bounded hz) (he.law hz)
  have := hP.prob
  have l : landing s z =ᵐ[P.prod P] fun _ => z := by
    filter_upwards [hP.starts z, hP.leaves hs.bounded z] with ω start e
    have now : stop s z ω = 0 :=
      nonpos_iff_eq_zero.mp ((least hs.isOpen e).2 (by rw [mem_ofPred_eq, start]; exact hz))
    rw [landing, now, start]
  rw [Measure.map_congr l,
    Measure.map_congr (show b =ᵐ[OAI.Analysis.Harmonic.circleMeasure] fun _ => z from he.outside hz)]
  simp

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Wiener
