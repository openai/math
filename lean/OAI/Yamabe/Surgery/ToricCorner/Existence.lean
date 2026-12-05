module

public import OAI.Yamabe.Surgery.ToricCorner.Geometry
import OAI.Yamabe.Surgery.ToricCorner.LabelLemmas
import OAI.Yamabe.Surgery.ToricCorner.PitchParameters
import OAI.Yamabe.Surgery.ToricCorner.PitchRectangle
import OAI.Yamabe.Surgery.ToricCorner.DiagonalBounds
import OAI.Yamabe.Surgery.ToricCorner.ShearIdentities
import OAI.Yamabe.Surgery.ToricCorner.CenterProperties
import OAI.Yamabe.Surgery.ToricCorner.CenterIdentities

namespace OAI

/-!
# Finishing the toric construction

 Here we combine scheduling, pin, shear, and center
results to meet the SectorConditions. See especially:

* `Parameters.field`: the model as function of sector, threshold, momenta.
* `Parameters.fits`, `Parameters.plain`: compatibility across seams and on large edges.
* `toric_construction`: main theorem.
-/

noncomputable section

open scoped Matrix ContDiff
open Filter Topology

namespace Yamabe.Surgery.ToricCorner.Assembly

/-!
## GlobalBounds-local criterion for a toric solution

For constructing the solutions it suffices to prove smoothness and seam
compatibility locally in the pair (threshold, point), since we have a
compact reduction of the threshold.

And it suffices to have rectangle statements comparing to some scale
balanced for the metric, rather than to the metric directly.
-/

section

abbrev Family := Sector → ℝ → Vec → MetricCoefficients

abbrev Size := Sector → ℝ → Vec → ℝ

/-- Every parameter is modeled (by translation) on one in a fixed compact. -/
def Captured (f : Family) : Prop :=
  ∃ K : Set ℝ, IsCompact K ∧ ∀ D, ∃ D' ∈ K,
    ∀ᶠ t in 𝓝 D, ∀ s, f s t = f s (t + (D' - D))

/-- Instead of bad zone, just compare to the size in the x direction. -/
def Zone (E S R D : ℝ) (X : Size) (s : Sector) (p : Vec) : Prop :=
  ∃ w, Rectangle S R D s.x.pace (p 0) (p 1) w ∧
    ∀ q : Vec, 0 ≤ q 0 → p 1 / 3 ≤ q 1 → w ≤ E * X s D q

structure LocalBounds (C E S R ε D : ℝ) (f : Family) (X : Size) (s : Sector) (p : Vec) : Prop where
  bounds : Bounds (f s D) p C (X s D p) (X s.swap D (switch *ᵥ p))
  smooth : ∀ᶠ z in 𝓝 (D, p), ContDiffAt ℝ ∞ (Function.uncurry (f s)) z
  classify : SmallDefects (f s D) p ε ∨ Zone E S R D X s p ∨ Zone E S R D X s.swap (switch *ᵥ p)

structure GlobalBounds (C E S R ε δ : ℝ) (f : Family) (X : Size) : Prop where
  captured : Captured f
  size (s : Sector) (D : ℝ) (p : Vec) : p 0 ≤ X s D p ∧ X s D p ≤ max (p 0) 1
  stats (D : ℝ) {s : Sector} {p : Vec} (hs : s.Valid) (x : 0 ≤ p 0) (y : 0 ≤ p 1) :
    LocalBounds C E S R ε D f X s p
  symm (s D p) : (f s D p).matrix.IsSymm
  exc {s : Sector} (h : s.exceptional = true) : f s = fun _ => pairPinchedCollar (thin R 1)
  plain (D : ℝ) {s : Sector} {p : Vec} (hs : s.Valid) (x : 0 ≤ p 0) (y : 0 ≤ p 1)
      (edge : δ ≤ p 1 ∨ (s.x.pace = .special ∧ thin R (0.55 * S) ≤ p 1)) :
    ∀ᶠ z in 𝓝 (D, p), f s z.1 z.2 = s.x.seam.plain (s.x.pace.base S R) z.2
  swap (s D) : f s D = pullCoord switch (f s.swap D)
  fits (D : ℝ) {s t : Sector} {p : Vec} (hs : s.Valid) (ht : t.Valid)
      (m : s.Fits t) (x : p 0 = 0) (y : 0 ≤ p 1) :
    ∀ᶠ z in 𝓝 (D, p), f s z.1 z.2 = pullCoord s.x.seam.bend.cross (f t z.1) z.2

theorem Captured.uniform {f : Family} (h : Captured f)
    {p : Vec} {A : ℝ → Vec → Prop}
    (ha : ∀ D : ℝ, ∀ᶠ z in 𝓝 (D, p), A z.1 z.2)
    (step : ∀ D D', (∀ᶠ t in 𝓝 D, ∀ s, f s t = f s (t + (D' - D))) →
      (∀ s, f s D = f s D') → ∀ q, A D' q → A D q) :
    ∀ᶠ q in 𝓝 p, ∀ D, A D q := by
  obtain ⟨K, hK, reduce⟩ := h
  have uniform : ∀ᶠ q in 𝓝 p, ∀ D ∈ K, A D q := by
    apply hK.eventually_forall_of_forall_eventually (P := fun q D => A D q)
    intro D _
    exact (continuous_swap.tendsto (p, D)).eventually (ha D)
  filter_upwards [uniform] with q hq D
  obtain ⟨D', hD', he⟩ := reduce D
  have he' := he.self_of_nhds
  rw [show D + (D' - D) = D' by ring] at he'
  exact step D D' he he' q (hq _ hD')

variable {C E S R ε δ : ℝ} {f : Family} {X : Size}

theorem near_good {g : ℝ × Vec → MetricCoefficients} {x : ℝ × Vec}
    (hc : ContinuousAt g x) (hs : ∀ z, (g z).matrix.IsSymm) (h : (g x).IsPositive) :
    ∀ᶠ z in 𝓝 x, (g z).IsPositive := by
  have entry (i j : Fin 2) : ContinuousAt (fun z => (g z).matrix i j) x :=
    continuousAt_pi.mp (continuousAt_pi.mp hc.fst i) j
  have det : ContinuousAt (fun z => (g z).matrix.det) x := by
    simp only [Matrix.det_fin_two]
    exact ((entry 0 0).mul (entry 1 1)).sub ((entry 0 1).mul (entry 1 0))
  filter_upwards [(entry 0 0).eventually (lt_mem_nhds (h.diag_pos 0)),
    det.eventually (lt_mem_nhds h.det_pos)] with z hz hd
  exact MetricCoefficients.good_iff.mpr ⟨(hs z).apply 1 0, hz, hd⟩

theorem GlobalBounds.regular (h : GlobalBounds C E S R ε δ f X)
    {s : Sector} {p : Vec} (hs : s.Valid) (x : 0 ≤ p 0) (y : 0 ≤ p 1) :
    ∀ᶠ z in 𝓝 p, ∀ D, (f s D z).IsPositive ∧ ContDiffAt ℝ ∞ (Function.uncurry (f s)) (D, z) := by
  apply h.captured.uniform (A := fun D z =>
    (f s D z).IsPositive ∧ ContDiffAt ℝ ∞ (Function.uncurry (f s)) (D, z))
  · intro D
    have st := h.stats D hs x y
    have hg := near_good st.smooth.self_of_nhds.continuousAt (fun _ => h.symm _ _ _) st.bounds.good
    exact hg.and st.smooth
  · intro D D' he he' q hq
    refine ⟨by rw [he' s]; exact hq.1, ?_⟩
    let shift : ℝ × Vec → ℝ × Vec := fun z => (z.1 + (D' - D), z.2)
    have hc : ContDiffAt ℝ ∞ (Function.uncurry (f s) ∘ shift) (D, q) := by
      have hz : shift (D, q) = (D', q) := Prod.ext (by dsimp [shift]; ring) rfl
      apply ContDiffAt.comp
      · rw [hz]
        exact hq.2
      · unfold shift
        fun_prop
    apply hc.congr_of_eventuallyEq
    filter_upwards [(continuous_fst.tendsto (D, q)).eventually he] with z hz
    exact congrFun (hz s) z.2

theorem GlobalBounds.bad (h : GlobalBounds C E S R ε δ f X)
    {s : Sector} {D : ℝ} {p : Vec} (hs : s.Valid) (y : 0 ≤ p 1)
    (hz : Zone E S R D X s p) :
    BadZone (C * E ^ 2) S R D s (f s D) p := by
  obtain ⟨w, hw, wide⟩ := hz
  refine ⟨w, hw, ?_⟩
  intro q qx qy _
  have qy' : 0 ≤ q 1 := (div_nonneg y (by norm_num)).trans qy
  have b := (h.stats D hs qx qy').bounds
  calc
    _ ≤ (f s D q).matrix 0 0 * (E * X s D q) ^ 2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hw.width_pos.le (wide q qx qy) _) (b.good.diag_pos 0).le
    _ = ((f s D q).matrix 0 0 * (X s D q) ^ 2) * E ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right b.balanced.x (sq_nonneg E)

theorem GlobalBounds.solution (h : GlobalBounds C E S R ε δ f X) (hc : 1 ≤ C) (he : 1 ≤ E) :
    SectorConditions (C * E ^ 2) S R ε δ f where
  point D {s p} hs x y := by
    have cp : 0 < C := lt_of_lt_of_le zero_lt_one hc
    have le : C ≤ C * E ^ 2 := le_mul_of_one_le_right cp.le (one_le_pow₀ he)
    have st := h.stats D hs x y
    have b := st.bounds
    refine
      { good := b.good
        smooth := st.smooth
        weight_lower := (inv_anti₀ cp le).trans b.lower
        weight_upper := b.upper.trans le
        curl_le := b.p_le
        defect_le := b.q_le.trans le
        grad_le := b.grad.trans le
        radial := ?_
        angle := ?_
        exceptional := h.exc }
    · refine le_trans ?_ (b.balanced.x.trans le)
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ x (h.size s D p).1 _) (b.good.diag_pos 0).le
    · intro hx
      have size := h.size s D p
      refine (b.balanced.angularNormX.trans ?_).trans le
      apply mul_le_of_le_one_right cp.le
      exact pow_le_one₀ (x.trans size.1) (size.2.trans (max_le hx le_rfl))
  classify D {_ _} hs x y := by
    rcases (h.stats D hs x y).classify with tiny | z | z
    · exact .inl tiny
    · exact .inr (.inl (h.bad hs y z))
    · exact .inr (.inr (h.bad hs.swap (by simpa using x) z))
  regular hs x y := h.regular hs x y
  plain {s _} hs x y edge := by
    apply h.captured.uniform (A := fun D z => f s D z = s.x.seam.plain (s.x.pace.base S R) z)
    · exact fun D => h.plain D hs x y edge
    · intro D D' _ eq q hq
      rw [eq s]; exact hq
  swap {s _} _ _ _ := Eventually.of_forall fun z D => congrFun (h.swap s D) z
  fits {s t _} hs ht m x y := by
    apply h.captured.uniform (A := fun D z =>
      f s D z = pullCoord s.x.seam.bend.cross (f t D) z)
    · exact fun D => h.fits D hs ht m x y
    · intro D D' _ eq q hq
      rw [eq s, eq t]; exact hq

end

/-!
## The recipe

Here is the actual field on each Sector, using the center model, the two ray
models, and the separate product model on exceptional sectors. We gather
the parameters and assumptions for estimates in one context.

A ray is eligible if the transverse coordinate exceeds the tiny central
separation scale and also exceeds the width of the *opposite* pin (with
margin). We may use the ray recipe whenever eligible. Indeed on a double
eligibility region both are the very same product cusp.

Away from the center we can ensure one ray is eligible. If no special rays,
choose based on larger transverse coordinate. If a special ray, favor it,
as the only place it can fail is when its transverse coordinate is below or
equal to the central separation scale, undisturbed by shear.
-/

/-- Eligibility factor. -/
def K : ℝ := 3 * ExceptionalProfile.cut

lemma K_one : 1 ≤ K := by unfold K; linarith [ExceptionalProfile.cut_one]

lemma K_pos : 0 < K := lt_of_lt_of_le zero_lt_one K_one

/-- Escape factor for zone comparison (from schedule rectangles). -/
def escape : ℝ := ExceptionalProfile.cut * 262144

lemma escape_one : 1 ≤ escape := by unfold escape; linarith [ExceptionalProfile.cut_one]

/-- A few comparisons of exponential scales. -/
structure Margins (B S R δ η : ℝ) : Prop where
  pos : 0 < R
  narrow : (K * 2) * thin R 0.001 < 1
  tiny : 2 * thin R 0.001 < η
  deep : (K * 3) * thin R S < thin R (S - 0.01)
  core : B * thin R S < thin R (S - 0.01)
  flat : 4 * thin R (S - 0.01) < thin R (0.9 * S)
  inner : 8 * thin R (S - 0.01) < δ
  outer : thin R 0.995 < δ / 4
  small : K * thin R 1 < δ / 4

theorem margins (B : ℝ) {S δ η : ℝ} (hs : 100 ≤ S) (hd : 0 < δ) (he : 0 < η) :
    ∀ᶠ R in atTop, Margins B S R δ η := by
  have hd' : 0 < δ / 4 := by positivity
  have ds : S - 0.01 < S := by linarith
  have fs : 0.9 * S < S - 0.01 := by linarith
  filter_upwards [
    eventually_gt_atTop (0 : ℝ),
    eventually_mul_thin (show 0 < (0.001 : ℝ) by norm_num) (K * 2) zero_lt_one,
    eventually_mul_thin (show 0 < (0.001 : ℝ) by norm_num) 2 he,
    eventually_mul_thin_lt ds (K * 3),
    eventually_mul_thin_lt ds B,
    eventually_mul_thin_lt fs 4,
    eventually_mul_thin (show 0 < S - 0.01 by linarith) 8 hd,
    eventually_thin (show 0 < (0.995 : ℝ) by norm_num) hd',
    eventually_mul_thin zero_lt_one K hd'
  ] with R a b c d e f g h i
  exact ⟨a, b, c, d, e, f, g, h, i⟩

/-- Context at fixed parameters, including choices from the component constructions. -/
structure Parameters where
  S : ℝ
  R : ℝ
  ε : ℝ
  δ : ℝ
  hs : 100 ≤ S
  he : 0 < ε
  hd : 0 < δ

  schedules : TransitionConditions S R

  -- Center model, provided at all scales
  F : Family
  B : ℝ
  Ccore : ℝ
  core : CenterConditions F B Ccore

  -- Pair of independent pins
  Cpair : ℝ
  pair (s : ℝ) (hs : 0 < s) (p : Vec) :
    Bounds (pairPinchedCollar s) p Cpair (max |p 0| s) (max |p 1| s) ∧ SmallDefects (pairPinchedCollar s) p 0

  -- Ray models
  Cray : ℝ
  η : ℝ
  ray (a : Seam) (w : ℝ → ℝ) (r : ℝ) (p : Vec) :
    ValidPitch w → 0 ≤ p 0 → 0 < p 1 →
    let s := w (a.ax p)
    (p 0 ≤ K * s → a.amt ≠ 0 → s ≤ η * p 1) →
    p 1 + a.amt * shearShift s (p 0) ≠ 0 ∧
    Bounds (rayField a w r) p Cray (max (p 0) s) (p 1) ∧
    (speed w (a.ax p) = 0 ∨ ExceptionalProfile.cut * s < p 0 →
      SmallDefects (rayField a w r) p ε)

  C : ℝ
  pair_one : 1 ≤ Cpair
  core_le : Ccore * 2 ^ 2 ≤ C
  ray_le : Cray ≤ C
  pair_le : Cpair ≤ C

  margin : Margins B S R δ η

@[local simp] lemma switch_twice (p : Vec) : switch *ᵥ (switch *ᵥ p) = p := by
  rw [Matrix.mulVec_mulVec, switch_mul_switch, Matrix.one_mulVec]

namespace Parameters

variable (g : Parameters)

/-- Central scale. -/
abbrev L := thin g.R g.S

/-- Separating scale, much larger than the center model radius. -/
abbrev H := thin g.R (g.S - 0.01)

/-- Shallow pin scale. -/
abbrev shallow := thin g.R 1

/-- Threshold for switching off shear correction. -/
def cutoff := 4 / g.δ

abbrev pitch (r : Ray) := seamPitch g.S g.R r

def width (r : Ray) (D : ℝ) (p : Vec) := g.pitch r D (r.seam.ax p)

/-- Ray model, used around a given seam and out into the sector. -/
def strip (r : Ray) (D : ℝ) := rayField r.seam (g.pitch r D) g.cutoff

/-- x-ray model can be used: both center and the y-ray's pin have been cleared. -/
def eligible (s : Sector) (D : ℝ) (p : Vec) : Prop :=
  g.H < p 1 ∧ K * g.width s.y D (switch *ᵥ p) < p 1

open Classical in
/-- The toric field. The order of the two ray checks is immaterial. -/
def field : Family := fun s D p =>
  if s.exceptional = true then pairPinchedCollar g.shallow p
  else if g.eligible s D p then g.strip s.x D p
  else if g.eligible s.swap D (switch *ᵥ p) then pullCoord switch (g.strip s.y D) p
  else g.F s g.L p

/-- Local scale in x-direction: momentum itself except at the pin, use pin width. -/
def size : Size := fun s D p =>
  max (p 0) (if s.exceptional then g.shallow else g.width s.x D p)

lemma L_pos : 0 < g.L := thin_pos _ _

lemma H_pos : 0 < g.H := thin_pos _ _

lemma shallow_pos : 0 < g.shallow := thin_pos _ _

lemma shallow_le_one : g.shallow ≤ 1 :=
  (thin_strictAnti g.margin.pos zero_lt_one).le.trans_eq (thin_zero _)

lemma pitch_good (r D) : ValidPitch (g.pitch r D) := (g.schedules r).good D

lemma width_pos (r D p) : 0 < g.width r D p := (g.pitch_good r D).pos _

lemma width_le (r D p) : g.width r D p ≤ g.shallow := (g.schedules r).le D _

lemma size_bounds (s D) (p : Vec) :
    p 0 ≤ g.size s D p ∧ g.size s D p ≤ max (p 0) 1 := by
  unfold size
  refine ⟨le_max_left _ _, max_le_max_left _ ?_⟩
  split
  · exact g.shallow_le_one
  · exact (g.width_le ..).trans g.shallow_le_one

lemma continuous_width (r : Ray) :
    Continuous (Function.uncurry (g.width r)) := by
  have h : Continuous (fun z : ℝ × Vec => (z.1, r.seam.ax z.2)) := by
    unfold Seam.ax
    fun_prop
  exact (g.schedules r).smooth.continuous.comp h

lemma captured : Captured g.field := by
  obtain ⟨W, hW, red⟩ := g.schedules.compact g.hs
  refine ⟨W, hW, fun D => ?_⟩
  obtain ⟨D', hD', eq⟩ := red D
  refine ⟨D', hD', ?_⟩
  filter_upwards [eq] with t ht s
  funext p
  -- Generalize RHS parameter so rewriting terminates.
  generalize t + (D' - D) = u at *
  have he (r) (v) : g.eligible r t v ↔ g.eligible r u v := by
    simp only [eligible, width, pitch, ht]
  have hs (r) : g.strip r t = g.strip r u := by
    simp only [strip, pitch, ht]
  by_cases h₁ : g.eligible s t p
  · simp only [field, h₁, (he _ _).mp h₁, ite_true, hs]
  · by_cases h₂ : g.eligible s.swap t (switch *ᵥ p)
    · simp only [field, h₁, (he _ _).not.mp h₁, ite_false, h₂, (he _ _).mp h₂, ite_true, hs]
    · simp only [field, h₁, (he _ _).not.mp h₁, h₂, (he _ _).not.mp h₂, ite_false]

variable {r : Ray} {s : Sector} {D : ℝ} {p : Vec}

lemma eligible_open (he : g.eligible s D p) : ∀ᶠ z in 𝓝 (D, p), g.eligible s z.1 z.2 := by
  have c : Continuous (fun z : ℝ × Vec => z.2 1) := by fun_prop
  have sw : Continuous (fun z : ℝ × Vec => (z.1, switch *ᵥ z.2)) :=
    continuous_fst.prodMk ((mulV switch).continuous.comp continuous_snd)
  exact (c.continuousAt.eventually (lt_mem_nhds he.1)).and
    ((((g.continuous_width s.y).comp sw).const_mul K).continuousAt.eventually_lt
      c.continuousAt he.2)

lemma eligible_swap :
    g.eligible s.swap D (switch *ᵥ p) ↔
      g.H < p 0 ∧ K * g.width s.x D p < p 0 := by
  simp [eligible]

lemma width_deep (h : r.pace = .deep) : K * g.width r D p < g.H :=
  calc
    _ ≤ K * (3 * g.L) :=
      mul_le_mul_of_nonneg_left ((g.schedules r).deep h) K_pos.le
    _ < g.H := by rw [← mul_assoc]; exact g.margin.deep

lemma ax_bounds (a : Seam) (p : Vec) : |a.ax p - p 1| ≤ |p 0| := by
  rw [Seam.ax, add_sub_cancel_left, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) a.abs_amt_le

/-- If this isn't the special ray, pin width is negligible at the
overall scale (except in the center). -/
lemma width_narrow (h : r.pace ≠ .special) {t : ℝ} (ht : g.H ≤ t)
    (x : |p 0| ≤ t) (y : p 1 ≤ t) :
    K * g.width r D p < t ∧ g.width r D p ≤ g.η * t := by
  have tpos := g.H_pos.trans_le ht
  have a := (abs_le.mp ((ax_bounds r.seam p).trans x)).2
  have b : g.width r D p ≤ 2 * thin g.R 0.001 * t :=
    calc
      _ ≤ thin g.R 0.001 * max g.H (r.seam.ax p) := (g.schedules r).narrow h
      _ ≤ thin g.R 0.001 * (2 * t) :=
        mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith)) (thin_pos ..).le
      _ = _ := by ring
  constructor
  · apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left b K_pos.le)
    rw [← mul_assoc, ← mul_assoc]
    exact mul_lt_of_lt_one_left tpos g.margin.narrow
  · exact b.trans (mul_le_mul_of_nonneg_right g.margin.tiny.le tpos.le)

/-- If there's nonzero shear amount and we need its estimate, width is
small compared to transverse momentum, not just the overall scale. -/
lemma shear_small (h : r.Valid) (x : 0 ≤ p 0) (y : g.H < p 1)
    (strip : p 0 ≤ K * g.width r D p) (amt : r.seam.amt ≠ 0) :
    g.width r D p ≤ g.η * p 1 := by
  have ordinary : r.pace ≠ .special := fun e => amt (Seam.amt_eq_zero (h e))
  rcases le_total (p 0) (p 1) with le | le
  · exact (g.width_narrow ordinary y.le (by rwa [abs_of_nonneg x]) le_rfl).2
  · exact False.elim (strip.not_gt
      (g.width_narrow ordinary (y.le.trans le) (abs_of_nonneg x).le le).1)

lemma center_pitch (h : r.seam.ax p ≤ 4 * g.H) :
    g.width r D p = g.L * r.seam.bend.scale ∧
    speed (g.pitch r D) (r.seam.ax p) = 0 := by
  have le := h.trans g.margin.flat.le
  exact ⟨((g.schedules r).center le).trans (mul_comm ..),
    Classical.byContradiction fun e => le.not_gt ((g.schedules r).active e).1⟩

lemma cover_aux (hs : s.Valid) (x : g.H < p 0) (y : p 1 ≤ p 0) :
    g.eligible s D p ∨ g.eligible s.swap D (switch *ᵥ p) := by
  rw [g.eligible_swap]
  by_cases sp : s.x.pace = .special
  · rcases lt_or_ge g.H (p 1) with lt | le
    · exact .inl ⟨lt, (g.width_deep (hs.deep_y_of_special_x sp)).trans lt⟩
    · right
      refine ⟨x, lt_trans ?_ x⟩
      have ax : s.x.seam.ax p ≤ 4 * g.H := by
        rw [Seam.ax, Seam.amt_eq_zero (hs.x sp), zero_mul, add_zero]
        linarith [g.H_pos]
      rw [(g.center_pitch ax).1]
      calc
        _ ≤ K * (g.L * 3) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              ((s.x.seam.bend.scale_bounds).2.trans (by norm_num)) g.L_pos.le) K_pos.le
        _ < g.H := by rw [mul_comm g.L, ← mul_assoc]; exact g.margin.deep
  · have pos := g.H_pos.trans x
    exact .inr ⟨x, (g.width_narrow sp x.le (abs_of_pos pos).le y).1⟩

lemma cover (hs : s.Valid) :
    (p 0 ≤ g.H ∧ p 1 ≤ g.H) ∨
    g.eligible s D p ∨ g.eligible s.swap D (switch *ᵥ p) := by
  rcases le_total (p 1) (p 0) with le | le
  · rcases le_or_gt (p 0) g.H with h | h
    · exact .inl ⟨h, le.trans h⟩
    · exact .inr (g.cover_aux hs h le)
  · rcases le_or_gt (p 1) g.H with h | h
    · exact .inl ⟨le.trans h, h⟩
    · right
      rw [or_comm]
      simpa using g.cover_aux (D := D) (p := switch *ᵥ p) hs.swap
        (by simpa using h) (by simpa using le)

lemma eligible_seam (hs : s.Valid) (x : p 0 = 0) (y : g.H < p 1) :
    g.eligible s D p := by
  rcases g.cover (D := D) (p := p) hs with c | h | h
  · exact False.elim (y.not_ge c.2)
  · exact h
  · have pos := g.H_pos.trans (g.eligible_swap.mp h).1
    exact False.elim (pos.ne' x)

lemma field_exceptional (h : s.exceptional = true) :
    g.field s = fun _ => pairPinchedCollar g.shallow := by
  funext D p; simp [field, h]

lemma field_eligible (h : s.exceptional = false) (he : g.eligible s D p) :
    g.field s D p = g.strip s.x D p := by simp [field, h, he]

lemma germ_eligible (h : s.exceptional = false) (he : g.eligible s D p) :
    Function.uncurry (g.field s) =ᶠ[𝓝 (D, p)] Function.uncurry (g.strip s.x) :=
  (g.eligible_open he).mono fun _ hz => g.field_eligible h hz

end Parameters

/-!
## Exact overlaps

Verify the field fits on sector overlaps, including x/y symmetry,
and identify it at the edge of a sector (where it is to join an ordinary
seam metric).

The arguments for germs have no need of a uniform partition of
unity or simultaneous choices across sector charts. At an eligible
point we are on an open set of eligibility; at a center point each
possible nearby choice agrees with the center model. The ray/ray
overlap is the exact cusp product.
-/

namespace Parameters

variable (g : Parameters) {s t : Sector} {D : ℝ} {p : Vec}

lemma symm (s : Sector) (D : ℝ) (p : Vec) : (g.field s D p).matrix.IsSymm := by
  unfold field
  split
  · exact ExceptionalProfile.pair_symm _ _
  split
  · exact rayField_symm ..
  split
  · unfold pullCoord
    rw [MetricCoefficients.pull_matrix]
    have h : (g.strip s.y D (switch *ᵥ p)).matrix.IsSymm := rayField_symm ..
    unfold Matrix.IsSymm at *
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, h, mul_assoc]
  · exact g.core.symm s g.L g.L_pos p

/-- Ray/ray overlap. -/
lemma double (a : g.eligible s D p) (b : g.eligible s.swap D (switch *ᵥ p)) :
    g.strip s.x D p = pullCoord switch (g.strip s.y D) p := by
  unfold strip pullCoord
  have hx := (g.eligible_swap.mp b).2
  have hy : K * g.width s.y D (switch *ᵥ p) < (switch *ᵥ p) 0 := by simpa using a.2
  rw [rayField_cusp (g.pitch_good _ _) hx, rayField_cusp (g.pitch_good _ _) hy,
    switch_mulVec_zero, switch_mulVec_one]
  apply MetricCoefficients.ext_matrix
  · rw [MetricCoefficients.pull_matrix, MetricCoefficients.pack_matrix, MetricCoefficients.pack_matrix]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [switch, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [MetricCoefficients.pull, MetricCoefficients.pack, add_comm]

lemma swap (s : Sector) (D : ℝ) :
    g.field s D = pullCoord switch (g.field s.swap D) := by
  cases h : s.exceptional
  · funext p
    unfold pullCoord field
    have h' : ¬s.exceptional = true := by simp [h]
    rw [Sector.swap_exceptional, ite_eq_right h', ite_eq_right h', Sector.swap_x, Sector.swap_y, Sector.swap_swap,
      switch_twice]
    by_cases a : g.eligible s D p
    · by_cases b : g.eligible s.swap D (switch *ᵥ p)
      · rw [ite_eq_left a, ite_eq_left b]
        exact g.double a b
      · rw [ite_eq_left a, ite_eq_right b, ite_eq_left a, pullCoord, switch_twice]
        rw [MetricCoefficients.pull_pull _ (by simp) (by simp), switch_mul_switch, MetricCoefficients.pull_one]
    · by_cases b : g.eligible s.swap D (switch *ᵥ p)
      · rw [ite_eq_right a, ite_eq_left b, ite_eq_left b, pullCoord]
      · rw [ite_eq_right a, ite_eq_right b, ite_eq_right b, ite_eq_right a]
        exact congrFun (g.core.swap s g.L g.L_pos) p
  · rw [g.field_exceptional h, g.field_exceptional (s := s.swap) h]
    exact ExceptionalProfile.pair_swap _

lemma inner : 8 * g.H < g.δ := g.margin.inner

/-- At a central point, the x-ray model, when needed, is the center model. -/
lemma center_x (hs : s.Valid) (x : 0 ≤ p 0) (cx : p 0 ≤ g.H) (cy : p 1 ≤ g.H) :
    ∀ᶠ q in 𝓝 p, ∀ D, g.eligible s D q → g.strip s.x D q = g.F s g.L q := by
  rcases lt_or_eq_of_le cy with lt | eq
  · filter_upwards [(continuous_apply 1).continuousAt.eventually (gt_mem_nhds lt)] with q hq D he
    exact False.elim (he.1.not_gt hq)
  have c : g.B * g.L ≤ p 1 := eq.symm ▸ g.margin.core.le
  have cax : Continuous s.x.seam.ax := by unfold Seam.ax; fun_prop
  have ax : s.x.seam.ax p < 4 * g.H := by
    have h := (abs_le.mp (ax_bounds s.x.seam p)).2
    rw [abs_of_nonneg x] at h
    linarith [g.H_pos]
  have corr : p 1 < g.δ / 4 := by linarith [g.H_pos, g.inner]
  filter_upwards [
    g.core.tail hs g.L_pos x c,
    cax.continuousAt.eventually (gt_mem_nhds ax),
    (continuous_apply 1).continuousAt.eventually (gt_mem_nhds corr)
  ] with q model (hax : _ < _) (hq : q 1 < g.δ / 4) D _
  obtain ⟨w, z⟩ := g.center_pitch (D := D) hax.le
  have on : Real.smoothTransition (2 - g.cutoff * q 1) = 1 := by
    apply Real.smoothTransition.one_of_one_le
    have : g.cutoff * q 1 ≤ 1 := by
      rw [cutoff, div_mul_eq_mul_div, div_le_iff₀ g.hd]
      linarith
    linarith
  unfold width at w
  rw [model, strip, rayField_flat z on, w]

lemma center (hs : s.Valid) (h : s.exceptional = false) (x : 0 ≤ p 0) (y : 0 ≤ p 1)
    (cx : p 0 ≤ g.H) (cy : p 1 ≤ g.H) :
    ∀ᶠ q in 𝓝 p, ∀ D, g.field s D q = g.F s g.L q := by
  have sw : Continuous (fun p : Vec => switch *ᵥ p) := (mulV switch).continuous
  filter_upwards [
    g.center_x hs x cx cy,
    (sw.tendsto p).eventually
      (g.center_x hs.swap (by simpa using y) (by simpa using cy) (by simpa using cx))
  ] with q mx my D
  unfold field
  rw [ite_eq_right (by simp [h])]
  split
  · exact mx D ‹_›
  · split
    · conv_rhs => rw [g.core.swap s g.L g.L_pos]
      exact congrArg (fun d : MetricCoefficients => d.pull switch) (my D ‹_›)
    · rfl

lemma strip_fits {r : Ray} (x : p 0 = 0) :
    ∀ᶠ z in 𝓝 (D, p),
      g.strip r z.1 z.2 = pullCoord r.seam.bend.cross (g.strip r.rev z.1) z.2 := by
  have pos : |p 0| < 2 * ExceptionalProfile.cut * g.width r D p := by
    rw [x, abs_zero]
    have := g.width_pos r D p
    have : 0 < ExceptionalProfile.cut := lt_of_lt_of_le zero_lt_one ExceptionalProfile.cut_one
    positivity
  have cx : Continuous (fun z : ℝ × Vec => |z.2 0|) := by fun_prop
  filter_upwards [
    (cx.continuousAt (x := (D, p))).eventually_lt
      (((g.continuous_width r).const_mul (2 * ExceptionalProfile.cut)).continuousAt) pos
  ] with z hz
  exact rayField_cross (g.pitch_good _ _) hz.le

lemma fits (hs : s.Valid) (ht : t.Valid) (m : s.Fits t)
    (x : p 0 = 0) (y : 0 ≤ p 1) :
    ∀ᶠ z in 𝓝 (D, p),
      g.field s z.1 z.2 = pullCoord s.x.seam.bend.cross (g.field t z.1) z.2 := by
  have fixed := s.x.seam.bend.cross_mulVec_fixed x
  have c : Tendsto (fun z : ℝ × Vec => (z.1, s.x.seam.bend.cross *ᵥ z.2))
      (𝓝 (D, p)) (𝓝 (D, p)) := by
    have ct : Continuous (fun z : ℝ × Vec => (z.1, s.x.seam.bend.cross *ᵥ z.2)) :=
      continuous_fst.prodMk ((mulV s.x.seam.bend.cross).continuous.comp continuous_snd)
    simpa [fixed] using ct.tendsto (D, p)
  cases h : s.exceptional
  · have ht' := m.exceptional.trans h
    -- On the seam one never needs the other ray.
    rcases le_or_gt (p 1) g.H with le | lt
    · have cx : p 0 ≤ g.H := x.trans_le g.H_pos.le
      have pr := continuous_snd.tendsto (D, p)
      filter_upwards [
        pr.eventually (g.center hs h x.ge y cx le),
        c.eventually (pr.eventually (g.center ht ht' x.ge y cx le)),
        pr.eventually (g.core.cross hs ht (m.to_match h) g.L_pos x y)
      ] with z left right glue
      rw [left z.1, glue]
      unfold pullCoord
      exact congrArg (fun d : MetricCoefficients => d.pull s.x.seam.bend.cross) (right z.1).symm
    · filter_upwards [
        g.eligible_open (g.eligible_seam (D := D) hs x lt),
        c.eventually (g.eligible_open (g.eligible_seam ht x lt)),
        g.strip_fits (D := D) (r := s.x) x
      ] with z left right glue
      rw [g.field_eligible h left, glue]
      have eq := g.field_eligible ht' right
      rw [m.ray] at eq
      exact congrArg (fun d : MetricCoefficients => d.pull s.x.seam.bend.cross) eq.symm
  · filter_upwards with z
    rw [g.field_exceptional h, g.field_exceptional (m.exceptional.trans h), (hs.exceptionalX h).1]
    exact congrFun (ExceptionalProfile.pair_cross _) _

/-- In the far edge region, identify with ordinary seam.

At large transverse coordinate and small x the schedule is constant
and the seam correction is off. At larger x even the entire pin is
off. We state this also just across x=0.
-/
lemma far (h : s.exceptional = false) (x : -(g.δ / 4) < p 0) (y : g.δ / 2 < p 1) :
    g.field s D p = s.x.seam.plain (s.x.pace.base g.S g.R) p := by
  have eg : g.eligible s D p := by
    constructor
    · linarith [g.inner, g.H_pos]
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (g.width_le ..) K_pos.le)
        (g.margin.small.trans (by linarith [g.hd]))
  rw [g.field_eligible h eg, strip]
  rcases le_or_gt (p 0) (g.δ / 4) with le | lt
  · have ax : thin g.R 0.995 ≤ s.x.seam.ax p := by
      have a := (abs_le.mp (ax_bounds s.x.seam p)).1
      have : |p 0| ≤ g.δ / 4 := abs_le.mpr ⟨x.le, le⟩
      linarith [g.margin.outer]
    have z : speed (g.pitch s.x D) (s.x.seam.ax p) = 0 :=
      Classical.byContradiction fun e => ax.not_gt ((g.schedules s.x).active e).2.1
    have off : Real.smoothTransition (2 - g.cutoff * p 1) = 0 := by
      apply Real.smoothTransition.zero_of_nonpos
      rw [sub_nonpos, cutoff, div_mul_eq_mul_div, le_div_iff₀ g.hd]
      linarith
    rw [rayField_flat z off]
    have base : g.pitch s.x D (s.x.seam.ax p) = _ := (g.schedules s.x).base ax
    rw [base, tail_plain' _ _ _ _ (.inl rfl)]
  · have base_le : s.x.pace.base g.S g.R ≤ g.shallow := by
      rw [← (g.schedules s.x).base (D := D) le_rfl]
      exact (g.schedules s.x).le _ _
    have small {w : ℝ} (hw : w ≤ g.shallow) : 3 * ExceptionalProfile.cut * w < p 0 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hw K_pos.le) (g.margin.small.trans lt)
    rw [rayField_cusp (g.pitch_good _ _) (small (g.width_le s.x D p)),
      plain_cusp (PitchClass.base_pos ..) (small base_le)]

/-- The analogous statement for a special ray uses much more of the band.
Here nothing depends on a shear. -/
lemma band (hs : s.Valid) (h : s.exceptional = false) (sp : s.x.pace = .special)
    (y : thin g.R (0.6 * g.S) ≤ p 1) :
    g.field s D p = s.x.seam.plain (s.x.pace.base g.S g.R) p := by
  have hy : g.H < p 1 :=
    (thin_strictAnti g.margin.pos (by linarith [g.hs])).trans_le y
  have eg : g.eligible s D p := ⟨hy, (g.width_deep (hs.deep_y_of_special_x sp)).trans hy⟩
  have amt := Seam.amt_eq_zero (hs.x sp)
  have ax : thin g.R (0.6 * g.S) ≤ s.x.seam.ax p := by
    simpa [Seam.ax, amt] using y
  have z : speed (g.pitch s.x D) (s.x.seam.ax p) = 0 :=
    Classical.byContradiction fun e => ax.not_gt (((g.schedules s.x).active e).2.2 sp)
  have base : g.pitch s.x D (s.x.seam.ax p) = s.x.pace.base g.S g.R := by
    rw [sp]; exact (g.schedules s.x).special sp ax
  rw [g.field_eligible h eg, strip, rayField_flat z rfl, base, tail_plain' _ _ _ _ (.inr amt)]

lemma plain (hs : s.Valid) (x : 0 ≤ p 0)
    (edge : g.δ ≤ p 1 ∨ (s.x.pace = .special ∧ thin g.R (0.55 * g.S) ≤ p 1)) :
    ∀ᶠ z in 𝓝 (D, p), g.field s z.1 z.2 = s.x.seam.plain (s.x.pace.base g.S g.R) z.2 := by
  have c (i : Fin 2) : ContinuousAt (fun z : ℝ × Vec => z.2 i) (D, p) := by fun_prop
  cases h : s.exceptional
  · rcases edge with far | ⟨sp, band⟩
    · filter_upwards [
        (c 0).eventually (lt_mem_nhds (show -(g.δ / 4) < p 0 by linarith [g.hd])),
        (c 1).eventually (lt_mem_nhds (show g.δ / 2 < p 1 by linarith [g.hd]))
      ] with z zx zy
      exact g.far h zx zy
    · have hy : thin g.R (0.6 * g.S) < p 1 :=
        (thin_strictAnti g.margin.pos (by linarith [g.hs])).trans_le band
      filter_upwards [(c 1).eventually (lt_mem_nhds hy)] with z (zy : _ < z.2 1)
      exact g.band hs h sp zy.le
  · have edge' := edge.resolve_right (by simp [(hs.exceptionalX h).2])
    have hp : g.shallow < p 1 := by
      have le : g.shallow ≤ K * g.shallow := le_mul_of_one_le_left g.shallow_pos.le K_one
      linarith [g.margin.small, g.hd]
    rw [g.field_exceptional h, (hs.exceptionalX h).2]
    exact (continuous_snd.tendsto (D, p)).eventually
      (ExceptionalProfile.pair_plain g.shallow_pos (hs.exceptionalX h).1 hp)

end Parameters

/-!
## Estimates for the recipe

Given the overlap results these split into the center, ray and independent-pin
estimates directly. In the center we account for normalization of the widths by
bend scale, and in the ray case we pass through the schedule's rectangle
conversion.
-/

namespace Parameters

variable (g : Parameters) {s : Sector} {D : ℝ} {p : Vec}

abbrev Point (s : Sector) (D : ℝ) (p : Vec) : Prop :=
  LocalBounds g.C escape g.S g.R g.ε D g.field g.size s p

lemma swapped (a : g.Point s.swap D (switch *ᵥ p)) : g.Point s D p := by
  have diff : DifferentiableAt ℝ (g.field s.swap D) (switch *ᵥ p) := by
    have c : ContDiffAt ℝ ∞ (g.field s.swap D) (switch *ᵥ p) :=
      a.smooth.self_of_nhds.comp _ (contDiffAt_const.prodMk contDiffAt_id)
    exact c.differentiableAt (by simp)
  constructor
  · have b := a.bounds.swap diff
    rw [g.swap s D]
    simpa using b
  · have sw : ContDiff ℝ ∞ (fun z : ℝ × Vec => (z.1, switch *ᵥ z.2)) :=
      contDiff_fst.prodMk ((mulV switch).contDiff.comp contDiff_snd)
    have pull : ContDiff ℝ ∞ (fun d : MetricCoefficients => d.pull switch) :=
      MetricCoefficients.pull_contDiff switch
    rw [show g.field s = fun D => pullCoord switch (g.field s.swap D) from funext (g.swap s)]
    filter_upwards [(sw.continuous.tendsto (D, p)).eventually a.smooth] with z hz
    exact pull.contDiffAt.comp z
      (hz.comp (f := fun z : ℝ × Vec => (z.1, switch *ᵥ z.2)) z sw.contDiffAt)
  · rcases a.classify with tiny | zone | zone
    · left
      rw [g.swap s D]
      exact tiny.swap diff
    · exact .inr (.inr zone)
    · exact .inr (.inl (by simpa using zone))

lemma local_point (model : ℝ → Vec → MetricCoefficients)
    (eq : Function.uncurry (g.field s) =ᶠ[𝓝 (D, p)] Function.uncurry model)
    (sm : ∀ᶠ z in 𝓝 (D, p), ContDiffAt ℝ ∞ (Function.uncurry model) z)
    (b : Bounds (model D) p g.C (g.size s D p) (g.size s.swap D (switch *ᵥ p)))
    (classify : SmallDefects (model D) p g.ε ∨ Zone escape g.S g.R D g.size s p) :
    g.Point s D p := by
  have fixed : g.field s D =ᶠ[𝓝 p] model D :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually eq
  constructor
  · exact b.congr fixed
  · filter_upwards [sm, eq.eventually_nhds] with z hz ez
    exact hz.congr_of_eventuallyEq ez
  · exact classify.imp (fun tiny => tiny.congr fixed) .inl

lemma exceptional_point (h : s.exceptional = true) (x : 0 ≤ p 0) (y : 0 ≤ p 1) : g.Point s D p := by
  obtain ⟨b, t⟩ := g.pair _ g.shallow_pos p
  apply g.local_point (fun _ => pairPinchedCollar g.shallow)
  · rw [g.field_exceptional h]
  · exact Eventually.of_forall fun _ =>
      ((ExceptionalProfile.pair_contDiff g.shallow_pos).comp contDiff_snd).contDiffAt
  · simpa [size, h, abs_of_nonneg x, abs_of_nonneg y] using b.mono g.pair_le
  · exact .inl (t.mono g.he.le)

lemma center_size (h : s.exceptional = false)
    (x : 0 ≤ p 0) (cx : p 0 ≤ g.H) (cy : p 1 ≤ g.H) :
    max (p 0) g.L ≤ 2 * g.size s D p ∧
    g.size s D p ≤ 2 * max (p 0) g.L := by
  have ax : s.x.seam.ax p ≤ 4 * g.H := by
    have a := (abs_le.mp (ax_bounds s.x.seam p)).2
    rw [abs_of_nonneg x] at a
    linarith [g.H_pos]
  have eql : g.size s D p = max (p 0) (g.L * s.x.seam.bend.scale) := by
    simp [size, h, (g.center_pitch (D := D) ax).1]
  obtain ⟨lo, hi⟩ := s.x.seam.bend.scale_bounds
  constructor
  · have le : p 0 ≤ g.size s D p := (g.size_bounds ..).1
    have lo' : g.L * (1 / 2) ≤ g.size s D p := by
      rw [eql]
      exact (mul_le_mul_of_nonneg_left lo g.L_pos.le).trans (le_max_right ..)
    exact max_le (by linarith) (by linarith)
  · rw [eql]
    have hi' := mul_le_mul_of_nonneg_left hi g.L_pos.le
    exact max_le (by linarith [le_max_left (p 0) g.L]) (by linarith [le_max_right (p 0) g.L])

lemma center_point (hs : s.Valid) (h : s.exceptional = false)
    (x : 0 ≤ p 0) (y : 0 ≤ p 1) (cx : p 0 ≤ g.H) (cy : p 1 ≤ g.H) : g.Point s D p := by
  apply g.local_point (fun _ => g.F s g.L)
  · filter_upwards [(continuous_snd.tendsto (D, p)).eventually (g.center hs h x y cx cy)]
      with z hz
    exact hz z.1
  · exact Eventually.of_forall fun _ =>
      ((g.core.smooth s _ g.L_pos).comp contDiff_snd).contDiffAt
  · obtain ⟨x₁, x₂⟩ := g.center_size (D := D) h x cx cy
    obtain ⟨y₁, y₂⟩ := g.center_size (s := s.swap) (D := D) (p := switch *ᵥ p)
      h (by simpa using y) (by simpa using cy) (by simpa using cx)
    rw [switch_mulVec_zero] at y₁ y₂
    have b := g.core.bounds hs g.L_pos x y
    exact (b.rebase (by norm_num) (x.trans (le_max_left ..)) (y.trans (le_max_left ..))
      x₁ x₂ y₁ y₂).mono g.core_le
  · exact .inl ((g.core.tiny s _ g.L_pos p).mono g.he.le)

/-- Strong smoothness holds just from nonvanishing of the shifted coordinate. -/
lemma strip_smooth (r : Ray)
    (hn : p 1 + r.seam.amt * shearShift (g.width r D p) (p 0) ≠ 0) :
    ∀ᶠ z in 𝓝 (D, p), ContDiffAt ℝ ∞ (Function.uncurry (g.strip r)) z := by
  let w := Function.uncurry (g.width r)
  have ws : Continuous w := g.continuous_width r
  have cp (i : Fin 2) : Continuous (fun z : ℝ × Vec => z.2 i) := by fun_prop
  have div : Continuous (fun z : ℝ × Vec => z.2 0 / w z) :=
    (cp 0).div ws (fun _ => (g.width_pos ..).ne')
  have shift : Continuous (fun z : ℝ × Vec =>
      z.2 1 + r.seam.amt * shearShift (w z) (z.2 0)) :=
    (cp 1).add ((ws.mul (wave_contDiff.continuous.comp div)).const_mul _)
  filter_upwards [(shift.continuousAt (x := (D, p))).eventually_ne hn] with z hz
  exact rayField_smooth (g.schedules r).smooth.contDiffAt (g.width_pos ..) hz

lemma ray_point (rect : RectConversion ExceptionalProfile.cut g.S g.R)
    (hs : s.Valid) (h : s.exceptional = false) (x : 0 ≤ p 0)
    (eg : g.eligible s D p) : g.Point s D p := by
  obtain ⟨shift, b, tiny⟩ := g.ray s.x.seam (g.pitch s.x D) g.cutoff p
    (g.pitch_good _ _) x (g.H_pos.trans eg.1)
    (g.shear_small hs.x x eg.1)
  apply g.local_point (g.strip s.x) (g.germ_eligible h eg) (g.strip_smooth _ shift)
  · have sx : g.size s D p = max (p 0) (g.width s.x D p) := by simp [size, h]
    have sy : g.size s.swap D (switch *ᵥ p) = p 1 := by
      have wy : g.width s.y D (switch *ᵥ p) ≤ p 1 :=
        (le_mul_of_one_le_left (g.width_pos ..).le K_one).trans eg.2.le
      simpa [size, h] using wy
    rw [sx, sy]
    exact b.mono g.ray_le
  · rcases le_or_gt (p 0) (ExceptionalProfile.cut * g.width s.x D p) with le | lt
    · by_cases z : speed (g.pitch s.x D) (s.x.seam.ax p) = 0
      · exact .inl (tiny (.inl z))
      · right
        obtain ⟨w, hw, wide⟩ := rect hs.x x le z
        refine ⟨w, hw, fun q qx qy => ?_⟩
        have sz : g.size s D q = max (q 0) (g.width s.x D q) := by simp [size, h]
        rw [sz]
        exact wide _ _ qx qy
    · exact .inl (tiny (.inr lt))

lemma joint (rect : RectConversion ExceptionalProfile.cut g.S g.R) :
    GlobalBounds g.C escape g.S g.R g.ε g.δ g.field g.size where
  captured := g.captured
  size := g.size_bounds
  stats D {s p} hs x y := by
    cases h : s.exceptional
    · rcases g.cover (D := D) (p := p) hs with c | a | b
      · exact g.center_point hs h x y c.1 c.2
      · exact g.ray_point rect hs h x a
      · exact g.swapped (g.ray_point rect hs.swap h (by simpa using y) b)
    · exact g.exceptional_point h x y
  symm := g.symm
  exc := g.field_exceptional
  plain _ {_ _} hs x _ := g.plain hs x
  swap := g.swap
  fits _ {_ _ _} hs ht := g.fits hs ht

theorem solution (rect : RectConversion ExceptionalProfile.cut g.S g.R) :
    SectorConditions (g.C * escape ^ 2) g.S g.R g.ε g.δ g.field :=
  (g.joint rect).solution (g.pair_one.trans g.pair_le) escape_one

end Parameters

/-- The toric geometry construction. Uniform constant comes first, then
large-scale depth and small error and edge requirements, then it suffices
to take the exponential scale parameter large. -/
public theorem _root_.OAI.Yamabe.Surgery.ToricCorner.toric_construction : ToricConstruction := by
  obtain ⟨F, B, Ccore, _, _, core⟩ := exists_center
  obtain ⟨Cray, _, rays⟩ := rayField_bounds
  obtain ⟨Cpair, pair_one, pair⟩ := ExceptionalProfile.pair_stats
  let C := max (Ccore * 2 ^ 2) (max Cray Cpair)
  have pair_le : Cpair ≤ C := (le_max_right ..).trans (le_max_right ..)
  refine ⟨C * escape ^ 2, one_le_mul_of_one_le_of_one_le
    (pair_one.trans pair_le) (one_le_pow₀ escape_one), ?_⟩
  intro S ε δ hs he hd
  obtain ⟨η, eta_pos, ray⟩ := rays ε he
  filter_upwards [
    rampSpec hs,
    rectConversion ExceptionalProfile.cut_one hs,
    margins B hs hd eta_pos
  ] with R schedules rect margin
  let g : Parameters :=
    { S := S
      R := R
      ε := ε
      δ := δ
      hs := hs
      he := he
      hd := hd
      schedules := schedules
      F := F
      B := B
      Ccore := Ccore
      core := core
      Cpair := Cpair
      pair := pair
      Cray := Cray
      η := η
      ray := ray
      C := C
      pair_one := pair_one
      core_le := le_max_left ..
      ray_le := (le_max_left ..).trans (le_max_right ..)
      pair_le := pair_le
      margin := margin }
  exact ⟨g.field, g.solution rect⟩

end Yamabe.Surgery.ToricCorner.Assembly

end

end OAI
