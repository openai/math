module

public import OAI.NumberTheory.RankCircuits.LT.Amp.Smear
public import OAI.NumberTheory.RankCircuits.LT.Amp.Invariant

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Amp

open Filter Topology

open MeasureTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H]

set_option linter.unusedSectionVars false

abbrev Has (A : Amp G) (φ : G → ℂ) : Prop := A.Density Measure.haar φ

/-- Admits a compactly supported continuous density against Haar.
No differentiability is asserted. -/
def Smooth (A : Amp G) : Prop := ∃ φ, A.Has φ

variable {A B : Amp G} {φ : G → ℂ}

lemma Has.smooth (h : A.Has φ) : A.Smooth := ⟨_,h⟩

lemma Density.exists_change {μ : Measure G} [IsFiniteMeasureOnCompacts μ]
    [μ.IsMulLeftInvariant] (h : A.Density μ φ) (ν : Measure G) [ν.IsHaarMeasure] :
    ∃ ψ, A.Density ν ψ :=
  ⟨_, h.change_measure (c := (μ.haarScalarFactor ν : ENNReal))
    (μ.isMulLeftInvariant_eq_smul ν)⟩

lemma Density.smooth {μ : Measure G} [IsFiniteMeasureOnCompacts μ]
    [μ.IsMulLeftInvariant] (h : A.Density μ φ) : A.Smooth :=
  h.exists_change Measure.haar

lemma Smooth.exists_density (h : A.Smooth) (μ : Measure G) [μ.IsHaarMeasure] :
    ∃ φ, A.Density μ φ := by
  obtain ⟨_,d⟩ := h; exact d.exists_change μ

lemma smooth_zero : (0 : Amp G).Smooth := ⟨_,density_zero _⟩

lemma Smooth.add (h : A.Smooth) (h' : B.Smooth) : (A+B).Smooth := by
  obtain ⟨_,d⟩ := h; obtain ⟨_,d'⟩ := h'
  exact ⟨_,d.add d'⟩

lemma Smooth.smul (h : A.Smooth) (c : ℂ) : (c • A).Smooth := by
  obtain ⟨_,d⟩ := h; exact ⟨_,d.smul c⟩

lemma Smooth.neg (h : A.Smooth) : (-A).Smooth := by simpa using h.smul (-1)

lemma Smooth.sub (h : A.Smooth) (h' : B.Smooth) : (A-B).Smooth := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

lemma Smooth.mirror (h : A.Smooth) : A.mirror.Smooth := by
  obtain ⟨_,d⟩ := h; exact ⟨_,d.mirror⟩

lemma Smooth.weigh (h : A.Smooth) (φ : G → ℂ) : (A.weigh φ).Smooth := by
  by_cases c : Continuous φ
  · obtain ⟨_,d⟩ := h; exact ⟨_,d.weigh c⟩
  rw [weigh_of_not_continuous _ c]; exact smooth_zero

lemma Smooth.mul_left (h : A.Smooth) (B : Amp G) : (B*A).Smooth := by
  obtain ⟨_,d⟩ := h; exact ⟨_,d.mul_left B⟩

lemma Smooth.prod {B : Amp H} (h : A.Smooth) (h' : B.Smooth) : (A.prod B).Smooth := by
  obtain ⟨_,d⟩ := h; obtain ⟨_,d'⟩ := h'
  exact (d.prod d').smooth

lemma Smooth.push_equiv (h : A.Smooth) (e : G ≃ₜ* H) : (A.push e).Smooth := by
  obtain ⟨_,d⟩ := h
  exact Density.smooth (μ := Measure.haar.map e) (d.push_homeo e.toHomeomorph)

section
variable [(Measure.haar : Measure G).IsMulRightInvariant]

lemma Smooth.star (h : A.Smooth) : (star A).Smooth := by
  obtain ⟨_,d⟩ := h; exact ⟨_,d.star⟩

lemma Smooth.mul_right (h : A.Smooth) (B : Amp G) : (A*B).Smooth := by
  obtain ⟨_,d⟩ := h; exact ⟨_,d.mul_right B⟩

end

/-- Canonical continuous kernel; zero unless `Smooth`. -/
def kernel (A : Amp G) : G → ℂ := by
  classical
  exact if h : A.Smooth then h.choose else fun _ => 0

lemma Smooth.has (h : A.Smooth) : A.Has A.kernel := by
  rw [kernel,dite_eq_left h]; exact h.choose_spec

lemma Has.kernel_eq (h : A.Has φ) : A.kernel = φ := h.smooth.has.unique h

@[fun_prop] lemma continuous_kernel (A : Amp G) : Continuous A.kernel := by
  by_cases h : A.Smooth
  · exact h.has.cont
  rw [kernel,dite_eq_right h]; exact continuous_const

lemma compact_kernel (A : Amp G) : HasCompactSupport A.kernel := by
  by_cases h : A.Smooth
  · exact h.has.compact
  rw [kernel,dite_eq_right h]; exact HasCompactSupport.zero


/-- Amp of a test function against the default Haar. -/
def test (φ : G → ℂ) : Amp G := ofDensity Measure.haar φ

lemma smooth_test (φ : G → ℂ) : (test φ).Smooth := smooth_ofDensity _ _

lemma has_test (c : Continuous φ) (k : HasCompactSupport φ) : (test φ).Has φ :=
  density_ofDensity _ c k

lemma Smooth.test_kernel (h : A.Smooth) : test A.kernel = A := h.has.eq_ofDensity.symm

end OAI.NumberTheory.RankCircuits.LT.Amp
