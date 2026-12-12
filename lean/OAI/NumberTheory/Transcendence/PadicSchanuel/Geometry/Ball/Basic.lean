module

public import OAI.NumberTheory.Transcendence.TateAlgebra.Basic
public import Mathlib.RingTheory.KrullDimension.Basic

/-!
# Equations on a closed unit polydisc

The strict Tate algebra defines equations on a closed unit polydisc. An open
box is exhausted by strict closed polydiscs, which define its analytic
dimension. The evaluation, affine restriction, and coefficient extension
maps realize the corresponding operations on equations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Geometry

open Filter Topology TateAlgebra

variable (ι : Type) (K : Type*) [NontriviallyNormedField K]

/-- Unit closed polydisc coordinates. -/
abbrev Point := {x : ι → K // ∀ i, ‖x i‖ ≤ 1}

/-- Relative open polydisc. To leave a coordinate free, use radius greater than one. -/
structure OpenBox where
  center : Point ι K
  radius : ι → ℝ
  radius_pos : ∀ i, 0 < radius i

variable {ι K}

def OpenBox.carrier (box : OpenBox ι K) : Set (Point ι K) :=
  {x | ∀ i, ‖x.val i - box.center.val i‖ < box.radius i}

section
variable (L : Type*) [NontriviallyNormedField L] [NormedAlgebra K L]

def Point.extend (x : Point ι K) : Point ι L :=
  ⟨fun i ↦ algebraMap K L (x.val i), fun i ↦
    (norm_algebraMap' L _).trans_le (x.property i)⟩

def OpenBox.extend (box : OpenBox ι K) : OpenBox ι L :=
  ⟨box.center.extend L, box.radius, box.radius_pos⟩

end

variable [IsUltrametricDist K]

variable (ι K) in
abbrev Ball := T ι K 1

section Eval
variable [CompleteSpace K]

def Point.eval (x : Point ι K) : Ball ι K →ₐ[K] K :=
  T.eval (r := 1) x.property

@[simp]
lemma Point.eval_X (x : Point ι K) (i : ι) : x.eval (T.X i) = x.val i :=
  T.eval_X (r := 1) x.property i

lemma Point.continuous_eval (x : Point ι K) : Continuous x.eval :=
  T.continuous_eval (r := 1) x.property

def Zeros (I : Ideal (Ball ι K)) : Set (Point ι K) :=
  {x | I ≤ RingHom.ker x.eval}

end Eval

section Substitution

namespace Ball

variable (c s : Point ι K)

def affine (i : ι) : Ball ι K :=
  algebraMap K _ (c.val i) + algebraMap K _ (s.val i) * T.X i

lemma norm_affine_le (i : ι) : ‖affine c s i‖ ≤ 1 := by
  refine (T.norm_add_le_max ..).trans (max_le ((norm_algebraMap' _ _).trans_le (c.property i)) ?_)
  refine (norm_mul_le ..).trans ?_
  rw [norm_algebraMap', T.norm_X]
  exact (mul_one _).trans_le (s.property i)

variable [CompleteSpace K]

/-- Restrict by substituting `c + s X`. -/
def restrict : Ball ι K →ₐ[K] Ball ι K :=
  T.eval (r := 1) (norm_affine_le c s)

lemma restrict_X (i : ι) : restrict c s (T.X i) = affine c s i :=
  T.eval_X (r := 1) (norm_affine_le c s) i

lemma continuous_restrict : Continuous (restrict c s) :=
  T.continuous_eval (r := 1) (norm_affine_le c s)

end Ball

end Substitution

/-- Analytic dimension on the box, by concentric strict closed polydisc exhaustion. -/
def OpenBox.dim [CompleteSpace K] (box : OpenBox ι K)
    (I : Ideal (Ball ι K)) : WithBot ℕ∞ :=
  ⨆ s : Point ι K, ⨆ (_ : ∀ i, s.val i ≠ 0 ∧ ‖s.val i‖ < box.radius i),
    ringKrullDim (Ball ι K ⧸ I.map (Ball.restrict box.center s))

namespace Ball

lemma series_range (F : MvPowerSeries ι K) :
    F ∈ Set.range (T.series (r := 1)) ↔
      Tendsto (fun d ↦ MvPowerSeries.coeff d F) cofinite (𝓝 0) := by
  have : F ∈ Set.range (T.series (r := 1)) ↔ F ∈ subalgebra ι K 1 :=
    ⟨by rintro ⟨f,rfl⟩; exact f.property, fun h => ⟨⟨F,h⟩, rfl⟩⟩
  rw [this, tendsto_zero_iff_norm_tendsto_zero]
  change MvPowerSeries.IsRestricted (fun _ ↦ (1 : Radius).val) F ↔ _
  rw [T.restricted_iff]
  change Tendsto (fun d ↦ ‖MvPowerSeries.coeff d F‖ * 1 ^ _) _ _ ↔ _
  simp only [one_pow, mul_one]

lemma norm_eq (f : Ball ι K) : ‖f‖ = ⨆ d, ‖T.coeff d f‖ := by
  simpa using T.norm_eq f

lemma coeff_decay (f : Ball ι K) :
    Tendsto (fun d ↦ T.coeff d f) cofinite (𝓝 0) :=
  (series_range (T.series f)).mp ⟨f, rfl⟩

variable (L : Type*) [NontriviallyNormedField L] [IsUltrametricDist L] [NormedAlgebra K L]

lemma exists_extend :
    ∃ g : Ball ι K →+* Ball ι L, ∀ f,
      T.series (g f) = MvPowerSeries.map (algebraMap K L) (T.series f) := by
  let ρ : Ball ι K →+* MvPowerSeries ι L :=
    (MvPowerSeries.map (algebraMap K L)).comp T.series.toRingHom
  have h (f : Ball ι K) : ρ f ∈ subalgebra ι L 1 := by
    have r : ρ f ∈ Set.range (T.series (r := 1)) := by
      apply (series_range _).mpr
      simp_rw [ρ, RingHom.comp_apply, MvPowerSeries.coeff_map]
      have s := ((continuous_algebraMap K L).tendsto 0).comp (coeff_decay f)
      rw [map_zero] at s
      exact s
    obtain ⟨f', hf'⟩ := r
    rw [← hf']
    exact f'.property
  exact ⟨ρ.codRestrict (subalgebra ι L 1) h, fun _ ↦ rfl⟩

/-- Extend coefficients. -/
def extend : Ball ι K →+* Ball ι L :=
  (exists_extend L).choose

lemma series_extend (f : Ball ι K) :
    T.series (extend L f) = MvPowerSeries.map (algebraMap K L) (T.series f) :=
  (exists_extend L).choose_spec f

@[simp]
lemma coeff_extend (f : Ball ι K) (d) :
    T.coeff d (extend L f) = algebraMap K L (T.coeff d f) := by
  change MvPowerSeries.coeff d (T.series _) = _
  rw [series_extend, MvPowerSeries.coeff_map]; rfl

lemma norm_extend (f : Ball ι K) : ‖extend L f‖ = ‖f‖ := by
  simp only [norm_eq, coeff_extend, norm_algebraMap']

lemma continuous_extend : Continuous (extend L (ι := ι) (K := K)) :=
  (AddMonoidHomClass.isometry_of_norm (extend L) (norm_extend L)).continuous

@[simp]
lemma extend_X (i : ι) : extend L (T.X i : Ball ι K) = T.X i := by
  apply T.series_injective
  rw [series_extend, T.series_X, T.series_X, MvPowerSeries.map_X]

@[simp]
lemma extend_algebraMap (a : K) : extend L (algebraMap K (Ball ι K) a) =
    algebraMap L _ (algebraMap K L a) := by
  apply T.series_injective
  rw [series_extend, AlgHom.commutes, AlgHom.commutes]
  exact MvPowerSeries.map_C _ _

@[simp]
lemma extend_self (f : Ball ι K) : extend K f = f :=
  T.ext (by simp)

variable [CompleteSpace K]

lemma hasSum_eval (x : Point ι K) (f : Ball ι K) :
    HasSum (fun d ↦ T.coeff d f * mon x.val d) (x.eval f) := by
  simpa only [Point.eval_X, smul_eq_mul] using T.hasSum_map x.eval x.continuous_eval f

lemma hasSum_restrict (c s : Point ι K) (f : Ball ι K) :
    HasSum (fun d ↦ T.coeff d f • mon (affine c s) d) (restrict c s f) := by
  simpa only [restrict_X] using T.hasSum_map _ (continuous_restrict c s) f

/-- Summary for interpreting the conventions, including `Point.eval`,
`Ball.restrict` and `Ball.extend`. -/
theorem conventions :
    Function.Injective (T.series (ι := ι) (K := K) (r := 1)) ∧
    (∀ i : ι, T.series (T.X i : Ball ι K) = MvPowerSeries.X i) ∧
    (∀ F : MvPowerSeries ι K,
      F ∈ Set.range (T.series (r := 1)) ↔
        Tendsto (fun d ↦ MvPowerSeries.coeff d F) cofinite (𝓝 0)) ∧
    ∀ f : Ball ι K,
      (∀ d, T.coeff d f = MvPowerSeries.coeff d (T.series f)) ∧
      (‖f‖ = ⨆ d, ‖T.coeff d f‖) ∧
      (∀ x : Point ι K, HasSum (fun d ↦ T.coeff d f * mon x.val d) (x.eval f)) ∧
      (∀ c s, HasSum (fun d ↦ T.coeff d f • mon (affine c s) d) (restrict c s f)) ∧
      (∀ d, T.coeff d (extend L f) = algebraMap K L (T.coeff d f)) ∧
      extend K f = f :=
  ⟨T.series_injective, T.series_X, series_range,
    fun f ↦ ⟨fun _ ↦ rfl, norm_eq f, fun _ ↦ hasSum_eval _ _,
      fun _ _ ↦ hasSum_restrict _ _ _, coeff_extend L _, extend_self _⟩⟩

end Ball

end OAI.NumberTheory.Transcendence.PadicSchanuel.Geometry
