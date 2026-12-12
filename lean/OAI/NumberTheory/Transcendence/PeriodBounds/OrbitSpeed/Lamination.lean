module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.OrbitCosts
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.EnergyEstimates
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.PullbackTensor
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.VaryingFrames
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.PlanarFan
import Mathlib.Dynamics.Ergodic.Action.Regular

/-!
# Lamination trick

On a metric-flat with translations preserving the primitive,
the primitive evaluated on linear maps (with columns x, y)
gives an alternating bilinear form.

Indeed lower semicontinuity forces rank-one convexity (here the midpoint test) of cost
(by lamination on such maps). So its "linear-in-y" term must
be linear in x, since it has to work also as y is scaled, and
the quadratic-in-y term doesn't contribute to differences in x.

This will recover the dial in C.27 from a tangent primitive.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec
open Filter MeasureTheory SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel CAT
open scoped Topology NNReal
open Set MetricMesh

universe u v
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type v} [MetricSpace X]

def plane (x y : E) : ℂ →L[ℝ] E :=
  Complex.reCLM.smulRight x + Complex.imCLM.smulRight y

lemma plane_apply (x y : E) (z : ℂ) :
    plane x y z = z.re • x + z.im • y := rfl

@[simp] lemma plane_one (x y : E) : plane x y 1 = x := by simp [plane_apply]

@[simp] lemma plane_I (x y : E) : plane x y Complex.I = y := by simp [plane_apply]

lemma plane_self (f : ℂ →L[ℝ] E) : plane (f 1) (f Complex.I) = f := by
  ext z
  simp only [plane_apply, ← map_smul, ← map_add]
  congr 1
  apply Complex.ext <;> simp

/-- Triangle LSC input. -/
structure Tested (B : Form X) : Prop where
  int {K} {g : ℂ → X} (h : LipschitzWith K g) : IntegrableOn (B.cost g) patch
  lower {g : ℂ → X} {u : ℕ → ℂ → X} {K L} (h : LipschitzWith K g)
    (hu : ∀ n, LipschitzWith L (u n))
    (hc : ∀ z ∈ patch, Tendsto (fun n => u n z) atTop (𝓝 (g z)))
    (r : ℝ) (hr : r < ∫ z in patch, B.cost g z) :
    ∀ᶠ n in atTop, r < ∫ z in patch, B.cost (u n) z

/-- Flat input. -/
structure Belt (B : Form X) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  ok : B.Local
  p : E →L[ℝ] E →L[ℝ] ℝ
  symm : ∀ x y, p x y = p y x
  f : E → X
  sq (x y) : dist (f x) (f y) ^ 2 = p (x - y) (x - y)
  lip : ∃ K, LipschitzWith K f
  shift (x : E) : ∃ i : X → X, Isometry i ∧ B.MapsTo B i ∧ ∀ y, f (x + y) = i (f y)

namespace Belt

variable {B : Form X} (R : Belt B E)

lemma plane_loc (L : ℂ →L[ℝ] E) (s) : LocallyLipschitzOn s (R.f ∘ L) :=
  (R.lip.choose_spec.comp L.lipschitzWith).locallyLipschitz.locallyLipschitzOn

lemma constant (L : ℂ →L[ℝ] E) :
    ∃ b : ℝ, ∀ᵐ z ∂volume, B.beta (R.f ∘ L) z = b := by
  have hf := R.plane_loc L univ
  have hm := R.ok.aemeasurable isOpen_univ hf
  rw [Measure.restrict_univ] at hm
  refine exists_eventuallyEq_const_of_forall_separating MeasurableSet ?_
  intro U hU
  refine eventuallyEmptyOrUniv_iff.mp (aeconst_of_forall_preimage_vadd_ae_eq ℂ
    (hm.nullMeasurable hU) ?_)
  intro w
  obtain ⟨i, _, hi, eq⟩ := R.shift (L w)
  have d (z) : (fderiv ℝ (w + ·) z).det = 1 := by
    rw [fderiv_const_add, fderiv_fun_id]
    exact LinearMap.det_id
  have t : EqOn (i ∘ (R.f ∘ L)) ((R.f ∘ L) ∘ (w + ·)) univ :=
    fun _ _ => by simp only [Function.comp_apply, map_add, eq]
  have h := (hi isOpen_univ hf).and (R.ok.natural (e := (w + ·)) isOpen_univ isOpen_univ
    (mapsTo_univ _ _)
    ((contDiff_const.add contDiff_id).contDiffOn)
    (fun z _ => (d z).symm ▸ one_ne_zero) hf t)
  rw [Measure.restrict_univ] at h
  filter_upwards [h] with z ⟨hz, h⟩
  rw [d, mul_one, hz] at h
  change (B.beta _ (w + z) ∈ U) = _
  rw [← h]
  rfl

def b (x y : E) : ℝ := (R.constant (plane x y)).choose

lemma b_ae (L : ℂ →L[ℝ] E) : ∀ᵐ z ∂volume, B.beta (R.f ∘ L) z = R.b (L 1) (L Complex.I) := by
  rw (occs := .pos [1]) [← plane_self L]
  exact (R.constant _).choose_spec

lemma natural (L : ℂ →L[ℝ] E) (T : ℂ →L[ℝ] ℂ) (h : T.det ≠ 0) :
    R.b (L (T 1)) (L (T Complex.I)) = R.b (L 1) (L Complex.I) * T.det := by
  have h1 := R.ok.natural isOpen_univ isOpen_univ (mapsTo_univ _ _)
    T.contDiff.contDiffOn (by simpa) (R.plane_loc L _) (g := R.f ∘ (L.comp T)) (fun _ _ => rfl)
  rw [Measure.restrict_univ] at h1
  obtain ⟨z, h1, h2, h3⟩ := (h1.and ((R.b_ae (L.comp T)).and
    ((Measure.ContinuousLinearMap.quasiMeasurePreserving volume T h).ae (R.b_ae L)))).exists
  rw [h2, h3, T.fderiv] at h1
  exact h1

lemma skew (x y : E) : R.b x y = -R.b y x := by
  simpa [det_two] using R.natural (plane y x) (plane Complex.I 1) (by simp [det_two])

lemma hom (x y : E) (t : ℝ) : R.b x (t • y) = t * R.b x y := by
  have go (t : ℝ) (ht : t ≠ 0) (y : E) :
      R.b x (t • y) = t * R.b x y := by
    rw [mul_comm]
    have d : (plane 1 (t • Complex.I)).det = t := by simp [det_two]
    simpa only [plane_one, plane_I, map_smul, d] using
      R.natural (plane x y) (plane 1 (t • Complex.I)) (by rwa [d])
  by_cases h : t = 0
  · have := go 2 two_ne_zero 0
    simp only [h, zero_smul, zero_mul, smul_zero] at *
    linarith
  · exact go _ h _

lemma nn (x : E) : 0 ≤ R.p x x := by
  simpa [R.sq] using sq_nonneg (dist (R.f x) (R.f 0))

def val (x y : E) : ℝ := (R.p x x + R.p y y) / 2 + R.b x y

variable [Space X]

lemma dir_ae (L : ℂ →L[ℝ] E) : ∀ᵐ z ∂volume,
    dirichlet 1 (R.f ∘ L) z =
      (R.p (L 1) (L 1) + R.p (L Complex.I) (L Complex.I)) / 2 := by
  have h := ae_hasQAt_qField_open isOpen_univ (R.plane_loc L univ)
  rw [Measure.restrict_univ] at h
  filter_upwards [h] with z q
  have qv (v) : quad (qField (R.f ∘ L) z) v = R.p (L v) (L v) := by
    have lim := q.speed_sq v
    dsimp only [Function.comp_apply] at lim
    apply tendsto_nhds_unique lim
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [div_pow, R.sq, map_add, map_smul, add_sub_cancel_left,
      smul_apply, smul_eq_mul]
    field_simp
  simp [dirichlet, dens, Op.inverse_one, Op.det_one, qv]

lemma val_ae (x y : E) :
    ∀ᵐ z ∂volume, B.cost (R.f ∘ plane x y) z = R.val x y := by
  filter_upwards [R.dir_ae (plane x y), R.b_ae (plane x y)] with z d b
  change dirichlet 1 _ _ + _ = _
  rw [d, b, plane_one, plane_I]
  rfl

lemma val_nn (x y : E) : 0 ≤ R.val x y := by
  have h := R.ok.le isOpen_univ (R.plane_loc (plane x y) univ)
  rw [Measure.restrict_univ] at h
  obtain ⟨z, e, d⟩ := ((R.val_ae x y).and h).exists
  rw [← e]
  exact neg_le_iff_add_nonneg.mp ((neg_le_abs _).trans (d.trans
    (mapJac_le_dirichlet_one _ _)))

end Belt

/-! ## Triangle wave -/

/-- Germ of slope one on real coordinate (plus constant). -/
def bands (w : ℂ → ℝ) : Set ℂ :=
  {z | ∃ c, ∀ᶠ v in 𝓝 z, w v = c + v.re}

lemma isOpen_bands (w : ℂ → ℝ) : IsOpen (bands w) :=
  isOpen_iff_mem_nhds.mpr fun _ ⟨c, h⟩ => h.eventually_nhds.mono fun _ h' => ⟨c, h'⟩

structure Ridges (w : ℂ → ℝ) : Prop where
  lip : LipschitzWith 1 w
  slopes : ∀ᵐ z ∂volume, z ∈ bands w ∨ z ∈ bands (-w)

lemma ridges_small (n : ℕ) :
    ∃ w, Ridges w ∧ ∀ z ∈ patch, w z ∈ Icc 0 ((3 / 4) ^ n) := by
  induction n with
  | zero =>
    refine ⟨Complex.re, ⟨?_, .of_forall fun _ => .inl ⟨0, .of_forall fun _ => (zero_add _).symm⟩⟩,
      ?_⟩
    · exact lipschitzWith_iff_dist_le_mul.mpr fun x y => by
        simpa [Real.dist_eq, dist_eq_norm] using Complex.abs_re_le_norm (x - y)
    · intro z h
      obtain ⟨x, y, xy⟩ := mem_patch.mp h
      exact ⟨x, by linarith⟩
  | succ n ih =>
    obtain ⟨w, ⟨l, s⟩, b⟩ := ih
    let t : Set ℝ := Ioo ((3 / 4) ^ n / 4) ((3 / 4) ^ n * 3 / 4)
    obtain ⟨a, ⟨al, au⟩, ha⟩ :
        (t \ {a | 0 < volume {z | w z = a}}).Nonempty := by
      refine sdiff_nonempty.mpr fun sub => ?_
      have ne : t.Nonempty := nonempty_Ioo.mpr (by
        linarith [show (0:ℝ) < (3 / 4) ^ n by positivity])
      exact (isOpen_Ioo.measure_pos volume ne).ne'
        (measure_mono_null sub
          ((Measure.countable_meas_level_set_pos l.continuous.measurable).measure_zero volume))
    refine ⟨_, ⟨by simpa only [one_mul] using (LipschitzWith.dist_right a).comp l, ?_⟩, ?_⟩
    · have h : ∀ᵐ z ∂volume, w z ≠ a := by simpa [ae_iff] using ha
      filter_upwards [s, h] with z hs ne
      rcases ne.lt_or_gt with hz | hz
      · have ha := l.continuous.continuousAt.eventually (gt_mem_nhds hz)
        rcases hs with ⟨c, h⟩ | ⟨c, h⟩
        · exact .inr ⟨c - a, (ha.and h).mono fun v ⟨hv, e⟩ => by
            rw [Pi.neg_apply, Function.comp_apply, Real.dist_eq, abs_of_pos (sub_pos.mpr hv), e]
            ring⟩
        · exact .inl ⟨a + c, (ha.and h).mono fun v ⟨hv, e⟩ => by
            rw [Function.comp_apply, Real.dist_eq, abs_of_pos (sub_pos.mpr hv), sub_eq_add_neg,
              ← Pi.neg_apply, e, add_assoc]⟩
      · have ha := l.continuous.continuousAt.eventually (lt_mem_nhds hz)
        rcases hs with ⟨c, h⟩ | ⟨c, h⟩
        · exact .inl ⟨c - a, (ha.and h).mono fun v ⟨hv, e⟩ => by
            rw [Function.comp_apply, Real.dist_eq, abs_of_neg (sub_neg.mpr hv), e]
            ring⟩
        · exact .inr ⟨a + c, (ha.and h).mono fun v ⟨hv, e⟩ => by
            rw [Pi.neg_apply, Function.comp_apply, Real.dist_eq, abs_of_neg (sub_neg.mpr hv),
              neg_neg, sub_eq_add_neg, ← Pi.neg_apply, e, add_assoc]⟩
    · intro z hz
      obtain ⟨lo, hi⟩ := b z hz
      rw [pow_succ]
      exact ⟨dist_nonneg, abs_le.mpr ⟨by linarith, by linarith⟩⟩

namespace Belt

variable {B : Form X} (R : Belt B E)

def streak (x y d : E) (w : ℂ → ℝ) (z : ℂ) : X :=
  R.f (w z • d + plane x y z)

lemma streak_neg (x y d : E) (w : ℂ → ℝ) :
    R.streak x y d (-w) = R.streak x y (-d) w := by ext; simp [streak]

lemma streak_lip (x y d : E) :
    ∃ K, ∀ w : ℂ → ℝ, LipschitzWith 1 w → LipschitzWith K (R.streak x y d w) :=
  ⟨_, fun _ h => R.lip.choose_spec.comp
    ((((ContinuousLinearMap.id ℝ ℝ).smulRight d).lipschitzWith.comp h).add
      (plane x y).lipschitzWith)⟩

variable [Space X]
  [MeshCosts.CuspComparison.{v}] [MeshCosts.Scale.{v, v}]

lemma streak_band (x y d : E) (w : ℂ → ℝ) :
    ∀ᵐ z ∂volume, z ∈ bands w →
      B.cost (R.streak x y d w) z = R.val (x + d) y := by
  have h : MeshCosts.Match B B (R.f ∘ plane (x + d) y) (R.streak x y d w) (bands w) := by
    rintro z ⟨c, h⟩
    obtain ⟨i, hi, m, e⟩ := R.shift (c • d)
    refine ⟨i, hi, m, h.mono fun v hv => ?_⟩
    simp only [Function.comp_apply, streak, plane_apply, ← e, hv, add_smul, smul_add]
    congr 1
    abel
  filter_upwards [(ae_restrict_iff' (isOpen_bands w).measurableSet).mp
      (h.cost R.ok (isOpen_bands w) (R.plane_loc _ _)),
    R.val_ae (x + d) y] with z h1 h2 hz using (h1 hz).trans h2

lemma streak_integrals (test : Tested B) (x y d : E) {w : ℂ → ℝ} (hw : Ridges w) :
    (∫ z in patch, B.cost (R.streak x y d w) z) +
      (∫ z in patch, B.cost (R.streak x y (-d) w) z) =
    volume.real patch * (R.val (x + d) y + R.val (x + -d) y) := by
  rw [← integral_add (test.int ((R.streak_lip x y d).choose_spec w hw.lip))
    (test.int ((R.streak_lip x y (-d)).choose_spec w hw.lip)), ← smul_eq_mul, ← setIntegral_const]
  apply integral_congr_ae
  apply ae_restrict_of_ae
  filter_upwards [hw.slopes,
      R.streak_band x y d w, R.streak_band x y (-d) w,
      R.streak_band x y d (-w), R.streak_band x y (-d) (-w)] with z hz pp np pn nn
  rcases hz with hz | hz
  · rw [pp hz, np hz]
  · rw [streak_neg] at pn
    rw [streak_neg, neg_neg] at nn
    rw [pn hz, nn hz, add_comm]

lemma convex (test : Tested B) (x y d : E) :
    2 * R.val x y ≤ R.val (x + d) y + R.val (x + -d) y := by
  choose w slopes bound using ridges_small
  have hw (z) (hz : z ∈ patch) : Tendsto (fun n => w n z) atTop (𝓝 0) :=
    squeeze_zero (fun n => (bound n z hz).1) (fun n => (bound n z hz).2)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  by_contra! hin
  let r := volume.real patch * ((R.val (x + d) y + R.val (x + -d) y) / 2)
  have lip := R.lip.choose_spec
  have lower (d' : E) : ∀ᶠ n in atTop, r < ∫ z in patch, B.cost (R.streak x y d' (w n)) z := by
    refine test.lower (lip.comp (plane x y).lipschitzWith)
      (fun n => (R.streak_lip x y d').choose_spec _ (slopes n).lip)
      ?_ _ ?_
    · intro z hz
      exact lip.continuous.continuousAt.tendsto.comp
        (by simpa using ((hw z hz).smul_const d').add_const (plane x y z))
    · rw [integral_congr_ae (show _ =ᵐ[volume.restrict patch] fun _ => R.val x y from
         ae_restrict_of_ae (R.val_ae x y)), setIntegral_const]
      exact mul_lt_mul_of_pos_left (by linarith only [hin]) volumeReal_patch_pos
  obtain ⟨n, h, h'⟩ := ((lower d).and (lower (-d))).exists
  have lt := add_lt_add h h'
  rw [R.streak_integrals test x y d (slopes n)] at lt
  dsimp [r] at lt
  linarith only [lt]

lemma middle_b (test : Tested B) (x y d : E) :
    2 * R.b x y = R.b (x + d) y + R.b (x + -d) y := by
  let c := R.p (x + d) (x + d) / 2 + R.p (x + -d) (x + -d) / 2 - R.p x x
  rw [← sub_eq_zero]
  generalize he : 2 * R.b x y - (R.b (x + d) y + R.b (x + -d) y) = e
  have h (t : ℝ) : t * e ≤ c := by
    have := R.convex test x (t • y) d
    rw [val, val, val, hom, hom, hom] at this
    rw [← he]
    unfold c
    linarith only [this]
  by_contra hn
  have := h ((c + 1) / e)
  rw [div_mul_cancel₀ _ hn] at this
  linarith only [this]

lemma b_add (test : Tested B) (x y d : E) :
    R.b (x + y) d = R.b x d + R.b y d := by
  have tw (z : E) : R.b (z + z) d = 2 * R.b z d := by
    rw [skew, skew R z d, ← two_smul ℝ _, R.hom, mul_neg]
  have := R.middle_b test (x + y) d (x - y)
  rw [show x + y + (x - y) = x + x by abel, show x + y + -(x - y) = y + y by abel,
    tw, tw] at this
  linarith only [this]

/-- The lamination conclusion. Together with `b_ae` this reads the primitive
on linear maps as an alternating bilinear form. -/
theorem dial [FiniteDimensional ℝ E] (test : Tested B) :
    ∃ D : Dial E, D.p = R.p ∧ ∀ x y, D.b x y = R.b x y := by
  let lin := LinearMap.mk₂ ℝ R.b (R.b_add test)
    (fun _ x y => by rw [skew, hom, skew R x y, smul_eq_mul, mul_neg])
    (fun x y z => by rw [skew, R.b_add test, skew R x y, skew R x z, neg_add])
    (fun _ _ _ => R.hom ..)
  let b := (LinearMap.toContinuousLinearMap.toLinearMap.comp lin).toContinuousLinearMap
  refine ⟨⟨R.p, b, R.symm, R.nn, ?_, R.val_nn⟩, rfl, fun _ _ => rfl⟩
  intro x
  change R.b x x = 0
  linarith [R.skew x x]

end Belt
end OAI.NumberTheory.Transcendence.PeriodBounds.Vec
