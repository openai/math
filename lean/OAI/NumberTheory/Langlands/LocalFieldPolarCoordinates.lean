module

public import OAI.NumberTheory.Langlands.MulHaar
public import OAI.MeasureTheory.Langlands.HaarProb

/-!
# Polar coordinates for the multiplicative group of a local field
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open MeasureTheory.Langlands

open _root_.MeasureTheory Set

variable (K : Type) [NontriviallyNormedField K] [LocalFld K]

/-- Group of local units (norm-one subgroup; also at archimedean places). -/
def localUnit : Subgroup Kˣ := (localTime K).ker

theorem mem_localUnit_time (x : Kˣ) :
    x ∈ localUnit K ↔ localTime K x = 1 := Iff.rfl

theorem mem_localUnit (x : Kˣ) : x ∈ localUnit K ↔ ‖(x : K)‖ = 1 := by
  rw [mem_localUnit_time]
  constructor
  · intro h
    rw [norm_of_localTime, h]
    simp
  · intro h
    change (localTime K x).toAdd = 0
    rw [localTime_norm, h]
    simp

instance : CompactSpace (localUnit K) :=
  isCompact_iff_compactSpace.mp
    ((isProperMap_localTime K).isCompact_preimage (isCompact_singleton (x := 1)))

@[simp] theorem localUnit_time (x : localUnit K) : localTime K x = 1 :=
  x.prop

variable {D : Type*} [Group D] [TopologicalSpace D]

/-- Combine time and unit coordinates. -/
def localPolar (s : D →ₜ* Kˣ) : D × localUnit K →ₜ* Kˣ where
  toFun p := s p.1 * (p.2 : Kˣ)
  map_one' := by simp
  map_mul' x y := by simp [mul_mul_mul_comm]
  continuous_toFun := (s.continuous.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)

variable (s : D →ₜ* Kˣ)

theorem localPolar_apply (p : D × localUnit K) : localPolar K s p = s p.1 * (p.2 : Kˣ) := rfl

theorem localTime_localPolar (p : D × localUnit K) :
    localTime K (localPolar K s p) = localTime K (s p.1) := by
  rw [localPolar_apply, map_mul, localUnit_time, mul_one]

theorem surjective_localPolar
    (hs : ∀ x : Kˣ, ∃ t, localTime K (s t) = localTime K x) :
    Function.Surjective (localPolar K s) := by
  intro x
  obtain ⟨t, ht⟩ := hs x
  have h : (s t)⁻¹ * x ∈ localUnit K := by
    rw [mem_localUnit_time, map_mul, map_inv, ht, inv_mul_cancel]
  exact ⟨(t, ⟨_, h⟩), mul_inv_cancel_left _ _⟩

variable [MeasurableSpace K] [BorelSpace K]
  [MeasurableSpace D] [BorelSpace D] [IsTopologicalGroup D] [SecondCountableTopology D]

theorem localPolar_preserving (hs : Function.Surjective (localPolar K s))
    (μ : Measure D) [μ.IsMulLeftInvariant] [SigmaFinite μ]
    (h : μ ((fun t => (localTime K (s t)).toAdd) ⁻¹' Icc (-1 / 2) (1 / 2)) = 1) :
    MeasurePreserving (localPolar K s) (μ.prod (haarProb (localUnit K))) (mulHaar K) := by
  have hm : Measurable (localPolar K s) := (localPolar K s).continuous.measurable
  have : (Measure.map (localPolar K s) (μ.prod (haarProb (localUnit K)))).IsMulLeftInvariant :=
    isMulLeftInvariant_map (localPolar K s).toMonoidHom.toMulHom hm hs
  refine ⟨hm, eq_mulHaar K _ ?_⟩
  let τ (x : Kˣ) := (localTime K x).toAdd
  have hc : Continuous τ := (localTime K).continuous
  let I : Set ℝ := Icc (-1 / 2) (1 / 2)
  have he : localPolar K s ⁻¹' (τ ⁻¹' I) = ((τ ∘ s) ⁻¹' I) ×ˢ univ := by
    ext
    simp [τ, localTime_localPolar]
  rw [Measure.map_apply hm (measurableSet_Icc.preimage hc.measurable), he,
    Measure.prod_prod, measure_univ, mul_one]
  exact h

end OAI.NumberTheory.Langlands
