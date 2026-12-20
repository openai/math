module

public import OAI.NumberTheory.RankCircuits.LT.Amp.Fubini
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Amp

open Filter Topology
open MeasureTheory

variable {X Y : Type*}
  [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}
  {φ ψ f : X → ℂ} {A B : Amp X}

/-- Continuous, compactly supported density for A relative to μ. -/
structure Density (A : Amp X) (μ : Measure X) (φ : X → ℂ) : Prop where
  cont : Continuous φ
  compact : HasCompactSupport φ
  eval : ∀ {f : X → ℂ}, Continuous f → A f = ∫ x, φ x * f x ∂μ

lemma Density.mass (h : A.Density μ φ) : A.mass = ∫ x, φ x ∂μ := by
  simpa [Amp.mass] using h.eval (continuous_const (y := 1))

lemma Density.eq (h : A.Density μ φ) (h' : B.Density μ φ) : A = B :=
  ext fun _ hf => (h.eval hf).trans (h'.eval hf).symm

lemma density_zero (μ : Measure X) : (0 : Amp X).Density μ (fun _ => 0) :=
  ⟨continuous_const,HasCompactSupport.zero,by simp⟩

lemma Density.weigh (h : A.Density μ φ) (hf : Continuous f) :
    (A.weigh f).Density μ (fun x => φ x * f x) := by
  refine ⟨h.cont.mul hf,h.compact.mul_right,?_⟩
  intro g hg
  rw [weigh_apply _ hf hg, h.eval (by fun_prop)]
  simp only [mul_assoc]

lemma Density.smul (h : A.Density μ φ) (c : ℂ) :
    (c • A).Density μ (fun x => c * φ x) := by
  simpa only [mul_comm _ c, weigh_const] using h.weigh (continuous_const (y := c))

lemma Density.neg (h : A.Density μ φ) : (-A).Density μ (fun x => -φ x) := by
  simpa using h.smul (-1)

lemma Density.within (h : A.Density μ φ) : A.Within (Function.support φ) := by
  intro f g hf hg e
  rw [h.eval hf,h.eval hg]
  congr 1
  funext x
  by_cases hz : φ x = 0
  · simp [hz]
  rw [e hz]

lemma Density.mirror (h : A.Density μ φ) :
    A.mirror.Density μ (fun x => star (φ x)) := by
  refine ⟨h.cont.star,h.compact.comp_left (star_zero _),?_⟩
  intro f hf
  rw [mirror_apply _ hf,h.eval (by fun_prop), ←starRingEnd_apply, ← integral_conj]
  simp only [starRingEnd_apply,star_mul',star_star]

variable [OpensMeasurableSpace X] [IsLocallyFiniteMeasure μ]

lemma integrable_mul_of_compact_left
    (μ : Measure X) [IsLocallyFiniteMeasure μ]
    (c : Continuous φ) (k : HasCompactSupport φ) (hf : Continuous f) :
    Integrable (fun x => φ x * f x) μ :=
  (c.mul hf).integrable_of_hasCompactSupport k.mul_right

lemma Density.integrable (h : A.Density μ φ) : Integrable φ μ :=
  h.cont.integrable_of_hasCompactSupport h.compact

lemma Density.integrable_mul (h : A.Density μ φ) (hf : Continuous f) :
    Integrable (fun x => φ x * f x) μ :=
  integrable_mul_of_compact_left μ h.cont h.compact hf

lemma Density.add (h : A.Density μ φ) (h' : B.Density μ ψ) :
    (A+B).Density μ (fun x => φ x + ψ x) := by
  refine ⟨h.cont.add h'.cont,h.compact.add h'.compact,?_⟩
  intro f hf
  rw [add_apply,h.eval hf,h'.eval hf, ← integral_add (h.integrable_mul hf) (h'.integrable_mul hf)]
  simp only [add_mul]

lemma Density.sub (h : A.Density μ φ) (h' : B.Density μ ψ) :
    (A-B).Density μ (fun x => φ x - ψ x) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

lemma densityEstimate (μ : Measure X) [IsLocallyFiniteMeasure μ]
    (c : Continuous φ) (k : HasCompactSupport φ) :
    Estimate (fun f => ∫ x, φ x * f x ∂μ) (∫ x, ‖φ x‖ ∂μ) (Function.support φ) := by
  refine ⟨integral_nonneg (fun _ => norm_nonneg _),?_⟩
  intro f hf r _ b
  rw [← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    (integrable_mul_of_compact_left μ c k hf).norm
    ((c.integrable_of_hasCompactSupport k).norm.mul_const r) ?_)
  intro x
  change ‖φ x * f x‖ ≤ _
  rw [norm_mul]
  by_cases hz : φ x = 0
  · simp [hz]
  exact mul_le_mul_of_nonneg_left (b x hz) (norm_nonneg _)

lemma Density.bound (h : A.Density μ φ) :
    A.Bound (∫ x, ‖φ x‖ ∂μ) (Function.support φ) := by
  have e := densityEstimate μ h.cont h.compact
  refine ⟨e.nonneg,?_⟩
  intro f hf r hr b
  rw [h.eval hf]
  exact e.le hf hr b

def ofDensity (μ : Measure X) [IsLocallyFiniteMeasure μ] (φ : X → ℂ) : Amp X := by
  classical
  refine if h : Continuous φ ∧ HasCompactSupport φ then
    build (fun f => ∫ x, φ x * f x ∂μ) ?_ else 0
  constructor
  · intro f g hf hg
    simp only [mul_add]
    exact integral_add (integrable_mul_of_compact_left μ h.1 h.2 hf)
      (integrable_mul_of_compact_left μ h.1 h.2 hg)
  · intro c f _
    simp only [mul_left_comm _ c]
    exact integral_const_mul ..
  exact ⟨_,_,h.2,(densityEstimate μ h.1 h.2).mono le_rfl (subset_tsupport _)⟩

lemma density_ofDensity (μ : Measure X) [IsLocallyFiniteMeasure μ]
    (c : Continuous φ) (k : HasCompactSupport φ) : (ofDensity μ φ).Density μ φ := by
  refine ⟨c,k,?_⟩
  intro f hf
  rw [ofDensity,dite_eq_left ⟨c,k⟩,build_apply _ hf]

lemma Density.eq_ofDensity (h : A.Density μ φ) : A = ofDensity μ φ :=
  h.eq (density_ofDensity μ h.cont h.compact)

lemma smooth_ofDensity (μ : Measure X) [IsLocallyFiniteMeasure μ] (φ : X → ℂ) :
    ∃ ψ, (ofDensity μ φ).Density μ ψ := by
  by_cases h : Continuous φ ∧ HasCompactSupport φ
  · exact ⟨_,density_ofDensity μ h.1 h.2⟩
  rw [ofDensity,dite_eq_right h]
  exact ⟨_,density_zero _⟩

variable [μ.IsOpenPosMeasure]

lemma Density.eq_zero (h : (0 : Amp X).Density μ φ) (x : X) : φ x = 0 := by
  by_contra hx
  have cp : Continuous fun x => ‖φ x‖ ^ 2 := h.cont.norm.pow 2
  have kp : HasCompactSupport (fun x => ‖φ x‖ ^ 2) :=
    h.compact.comp_left (g := fun z => ‖z‖ ^ 2) (by simp)
  have b := integral_pos_of_integrable_nonneg_nonzero (μ := μ) cp
    (cp.integrable_of_hasCompactSupport kp) (fun _ => sq_nonneg _) (x := x) (by simp [hx])
  have e := h.eval (f := fun x => (starRingEnd ℂ) (φ x)) h.cont.star
  simp only [zero_apply,Complex.mul_conj,Complex.normSq_eq_norm_sq,integral_complex_ofReal] at e
  exact b.ne' (by exact_mod_cast e.symm)

lemma Density.unique (h : A.Density μ φ) (h' : A.Density μ ψ) : φ = ψ := by
  have e := h.sub h'
  rw [sub_self] at e
  exact funext fun x => sub_eq_zero.mp (e.eq_zero x)

lemma Density.support_subset [NormalSpace X] [T2Space X]
    (h : A.Density μ φ) {s : Set X} (a : A.Within s) (hs : IsClosed s) :
    Function.support φ ⊆ s := by
  intro x hx
  by_contra ne
  obtain ⟨g,e,e',_⟩ := exists_continuous_zero_one_of_isClosed
    (t := {x}) hs isClosed_singleton (by simp [ne])
  have g0 (y) (hy : y ∈ s) : g y = 0 := e hy
  have g1 : g x = 1 := e' rfl
  have c : Continuous fun x => (g x : ℂ) := by fun_prop
  have d := h.weigh c
  rw [a.weigh_eq c (continuous_const (y := 0))
    (fun y hy => by simp [g0 y hy]), weigh_const,zero_smul] at d
  exact hx (by simpa [g1] using d.eq_zero x)

lemma Density.within_iff [NormalSpace X] [T2Space X]
    (h : A.Density μ φ) {s : Set X} (hs : IsClosed s) :
    A.Within s ↔ Function.support φ ⊆ s :=
  ⟨fun a => h.support_subset a hs,h.within.mono⟩

end OAI.NumberTheory.RankCircuits.LT.Amp
