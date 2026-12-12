module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Metric

/-!
# Calibration to equilateral and other reference shapes

Use bounded linear changes per face, after normalizing the global
length unit. We compare trail lengths directly; no need to take
infima.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh

open Set Filter Topology
open scoped NNReal

variable {ι : Type}

/-- Linear placements defining reference distances, in normalized units. -/
abbrev Shapes (ι : Type) := ι → ℂ →L[ℝ] ℂ

/-- Uniform size comparability and aspect ratio. -/
structure Aspect (a : Shapes ι) (K : ℝ≥0) : Prop where
  one_le : 1 ≤ K
  upper (i z w) : dist (a i z) (a i w) ≤ K * dist z w
  lower (i z w) : dist z w ≤ K * dist (a i z) (a i w)

/-- A placement making the triangle equilateral with unit side. -/
def equilateral : ℂ →L[ℝ] ℂ :=
  Complex.reCLM.smulRight 1 +
    Complex.imCLM.smulRight (⟨1/2, √3/2⟩ : ℂ)

lemma sq_norm_equilateral (z : ℂ) :
    ‖equilateral z‖^2 = z.re^2 + z.im^2 + z.re*z.im := by
  rw [Complex.sq_norm]
  simp [equilateral,Complex.normSq_apply]
  linear_combination z.im^2 / 4 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

lemma equilateral_unit (j : Fin 3) :
    dist (equilateral (corner j)) (equilateral (corner (j+1))) = 1 := by
  rw [dist_eq_norm_sub, ← map_sub]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [sq_norm_equilateral]
  fin_cases j <;> simp [corner]

lemma aspect_equilateral (ι : Type) : Aspect (fun _ : ι => equilateral) 2 := by
  refine ⟨by norm_num, fun _ z w => ?_, fun _ z w => ?_⟩
  all_goals
    rw [NNReal.coe_ofNat,dist_eq_norm_sub,dist_eq_norm_sub,← map_sub]
    apply le_of_sq_le_sq _ (by positivity)
    generalize z - w = x
    rw [mul_pow,sq_norm_equilateral,Complex.sq_norm,Complex.normSq_apply]
    nlinarith [sq_nonneg (x.re + x.im), sq_nonneg (x.re - x.im)]

variable {S : Type*}

/-- Face-wise chains, with lengths for the chosen shapes. -/
inductive Pace (p : ι → ℂ → S) (a : Shapes ι) : S → S → ℝ → Prop
  | refl (x) : Pace p a x x 0
  | step (i) {z w} : z ∈ patch → w ∈ patch →
      Pace p a (p i z) (p i w) (dist (a i z) (a i w))
  | trans {x y z r s} : Pace p a x y r → Pace p a y z s → Pace p a x z (r+s)

variable {p : ι → ℂ → S} {x y : S} {a : Shapes ι} {d : ℝ} {K : ℝ≥0}

lemma Trail.pace (h : Trail p x y d) (ha : Aspect a K) :
    ∃ s ≤ K * d, Pace p a x y s := by
  induction h with
  | refl => exact ⟨0, by simp, .refl _⟩
  | step i hz hw => exact ⟨_, ha.upper i .., .step i hz hw⟩
  | trans _ _ ih jh =>
    obtain ⟨r,hr,h⟩ := ih
    obtain ⟨s,hs,k⟩ := jh
    rw [mul_add]
    exact ⟨r+s, add_le_add hr hs, h.trans k⟩

lemma Pace.trail (h : Pace p a x y d) (ha : Aspect a K) :
    ∃ s ≤ K * d, Trail p x y s := by
  induction h with
  | refl => exact ⟨0, by simp, .refl _⟩
  | step i hz hw => exact ⟨_, ha.lower i .., .step i hz hw⟩
  | trans _ _ ih jh =>
    obtain ⟨r,hr,h⟩ := ih
    obtain ⟨s,hs,k⟩ := jh
    rw [mul_add]
    exact ⟨r+s, add_le_add hr hs, h.trans k⟩

variable {X : Type*} [PseudoMetricSpace X] {L : ℝ≥0}

/-- Lipschitz on faces for the chosen shapes. -/
def ShapeLip (a : Shapes ι) (L : ℝ≥0) (f : ι → ℂ → X) : Prop :=
  ∀ i, ∀ z ∈ patch, ∀ w ∈ patch,
    dist (f i z) (f i w) ≤ L * dist (a i z) (a i w)

lemma shapeLip_iff {f : S → X} :
    ShapeLip a L (fun i => f ∘ p i) ↔
      ∀ ⦃x y d⦄, Pace p a x y d → dist (f x) (f y) ≤ L * d := by
  constructor
  · intro h x y d hd
    induction hd with
    | refl => simp
    | step i hz hw => exact h i _ hz _ hw
    | trans _ _ ih jh =>
      rw [mul_add]
      exact (dist_triangle _ _ _).trans (add_le_add ih jh)
  · exact fun h i _ hz _ hw => h (.step i hz hw)

lemma ShapeLip.faceLip {f : ι → ℂ → X}
    (h : ShapeLip a L f) (ha : Aspect a K) : FaceLip (L*K) f :=
  fun i => LipschitzOnWith.of_dist_le_mul fun z hz w hw => by
    rw [NNReal.coe_mul, mul_assoc]
    exact (h i z hz w hw).trans (mul_le_mul_of_nonneg_left (ha.upper i z w) L.2)

lemma FaceLip.shapeLip {f : ι → ℂ → X}
    (h : FaceLip L f) (ha : Aspect a K) : ShapeLip a (L*K) f := by
  intro i z hz w hw
  rw [NNReal.coe_mul, mul_assoc]
  exact ((h i).dist_le_mul z hz w hw).trans (mul_le_mul_of_nonneg_left (ha.lower i z w) L.2)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh
