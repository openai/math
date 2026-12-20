module

public import OAI.NumberTheory.RankCircuits.Window.Heat.Gauss

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology


def phase (x : ℝ) : ℂ := Complex.exp (x * Complex.I)

@[fun_prop] lemma continuous_phase : Continuous phase := by unfold phase; fun_prop
@[fun_prop] lemma measurable_phase : Measurable phase := continuous_phase.measurable

lemma phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp [phase, add_mul, Complex.exp_add]

lemma gauss_phase (t : ℝ) : ∫ x, phase (t*x) ∂gauss = exp (-t^2) := by
  unfold phase
  push_cast
  rw [← charFun_apply_real, gauss, ProbabilityTheory.charFun_gaussianReal]
  push_cast
  ring_nf

def char₂ (μ : Measure (ℝ × ℝ)) (s t : ℝ) : ℂ :=
  ∫ z, phase (s * z.1 + t * z.2) ∂μ

lemma char₂_ext {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ s t, char₂ μ s t = char₂ ν s t) : μ = ν := by
  apply Measure.ext_of_charFunDual
  funext L
  have heq (z : ℝ × ℝ) : L z = L (1,0) * z.1 + L (0,1) * z.2 := calc
    _ = L (z.1 • (1,0) + z.2 • (0,1)) := by congr; ext <;> simp
    _ = _ := by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [charFunDual_apply, charFunDual_apply]
  -- avoid recursive simp rule
  generalize L (1,0) = s, L (0,1) = t at heq
  simp_rw [heq]
  exact h s t

lemma char₂_map {α : Type*} [MeasurableSpace α] {f : α → ℝ × ℝ}
    (hf : Measurable f) (μ : Measure α) (s t : ℝ) :
    char₂ (μ.map f) s t = ∫ x, phase (s * (f x).1 + t * (f x).2) ∂μ :=
  integral_map hf.aemeasurable (by fun_prop)

lemma mp_swap {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (h : ∀ s t, char₂ μ s t = char₂ μ t s) : MeasurePreserving Prod.swap μ μ := by
  refine ⟨by fun_prop, char₂_ext fun s t => ?_⟩
  rw [char₂_map (by fun_prop), h, char₂]
  simp only [Prod.fst_swap, Prod.snd_swap]
  simp_rw [add_comm (s * _)]

lemma gauss_prod_char (s t : ℝ) :
    char₂ (gauss.prod gauss) s t = exp (-(s^2 + t^2)) := by
  unfold char₂
  simp_rw [phase_add]
  rw [integral_prod_mul (fun x => phase (s*x)) (fun y => phase (t*y)),
    gauss_phase, gauss_phase, ← Complex.ofReal_mul, ← exp_add]
  ring_nf

def pairAt (θ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1, cos θ * z.1 + sin θ * z.2)

@[fun_prop] lemma measurable_pairAt (θ : ℝ) : Measurable (pairAt θ) := by
  unfold pairAt; fun_prop

def pair (θ : ℝ) : Measure (ℝ × ℝ) := (gauss.prod gauss).map (pairAt θ)

instance (θ : ℝ) : IsProbabilityMeasure (pair θ) := by
  unfold pair
  infer_instance

lemma pair_mp (θ : ℝ) : MeasurePreserving (pairAt θ) (gauss.prod gauss) (pair θ) :=
  ⟨by fun_prop, rfl⟩

lemma pair_char (θ s t : ℝ) :
    char₂ (pair θ) s t = exp (-(s^2 + t^2 + 2 * cos θ * s * t)) := by
  rw [pair, char₂_map (by fun_prop)]
  calc
    _ = char₂ (gauss.prod gauss) (s + t * cos θ) (t * sin θ) := by
      unfold char₂ pairAt
      congr 1
      funext z
      congr 1
      dsimp
      ring
    _ = _ := by
      rw [gauss_prod_char]
      congr 2
      linear_combination -(t^2) * sin_sq_add_cos_sq θ

lemma pair_swap (θ : ℝ) : MeasurePreserving Prod.swap (pair θ) (pair θ) := by
  apply mp_swap
  intro s t
  rw [pair_char, pair_char]
  ring_nf

lemma pair_fst (θ : ℝ) : MeasurePreserving Prod.fst (pair θ) gauss := by
  refine ⟨by fun_prop, ?_⟩
  rw [pair, Measure.map_map (by fun_prop) (by fun_prop)]
  exact measurePreserving_fst.map_eq

lemma pair_snd (θ : ℝ) : MeasurePreserving Prod.snd (pair θ) gauss :=
  (pair_fst θ).comp (pair_swap θ)

/-- Normalize after adding noise to second coordinate. -/
def heatPair (θ t u : ℝ) : Measure (ℝ × ℝ) :=
  (gauss.prod (pair θ)).map fun p =>
    (p.2.1, (p.2.2 + t * p.1) / u)

instance (θ t u : ℝ) : IsProbabilityMeasure (heatPair θ t u) := by
  unfold heatPair
  infer_instance

lemma heatPair_char (θ : ℝ) {t u : ℝ} (hu : u^2 = 1 + t^2) (a b : ℝ) :
    char₂ (heatPair θ t u) a b = exp (-(a^2+b^2+2 * cos θ * a * b / u)) := by
  have hu' : u ≠ 0 := by intro h; rw [h] at hu; nlinarith
  rw [heatPair, char₂_map (by fun_prop)]
  calc
    _ = (∫ x, phase (b*t/u * x) ∂gauss) * char₂ (pair θ) a (b/u) := by
      rw [char₂, ← integral_prod_mul]
      congr 1
      funext z
      rw [← phase_add]
      congr 1
      ring
    _ = _ := by
      rw [gauss_phase, pair_char, ← Complex.ofReal_mul, ← exp_add]
      congr 2
      field_simp
      linear_combination b^2 * hu

lemma heatPair_swap (θ : ℝ) {t u : ℝ} (hu : u^2 = 1 + t^2) :
    MeasurePreserving Prod.swap (heatPair θ t u) (heatPair θ t u) := by
  apply mp_swap
  intro a b
  rw [heatPair_char θ hu, heatPair_char θ hu]
  ring_nf

end OAI.NumberTheory.RankCircuits.Window
