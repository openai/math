module

public import OAI.NumberTheory.Langlands.TimeGroup.Measure
public import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Phase space at a prime

Paper 9 `sw:S1`. Fundamental domain of the phase quotient with (non-normalized)
measure, and the sequence of relative pitches at a phase pair. We use a fixed
half-open representative; the topology on this half-open domain is for
convenience working away from its endpoints, not intrinsic to the quotient.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

open MeasureTheory.Langlands

open TimeGroup _root_.MeasureTheory Set Multiplicative

variable (G : Type*) (p : Nat.Primes)

def phaseSet : Set (TimeGroup G) := {z | z.1.toAdd ∈ Ico 0 (logPrime p)}

/-- Absolute phase. -/
abbrev Phase := ↥(phaseSet G p)

/-- A horizontal/vertical pair of phases. -/
abbrev PhasePair := Phase G p × Phase G p

variable {G p} in
theorem Phase.time_mem (w : Phase G p) : w.val.1.toAdd ∈ Ico 0 (logPrime p) := w.2

theorem measurableSet_phaseSet [MeasurableSpace G] : MeasurableSet (phaseSet G p) :=
  (preserving_toAdd.measurable.comp measurable_fst) measurableSet_Ico

section

variable {G} [Group G]

/-- Frobenius and time. -/
def phaseStep (φ : G) : TimeGroup G := (ofAdd (logPrime p), φ)

variable {p}

/-- Conjugate Frobenius at a phase. -/
def phaseFrob (φ : G) (w : Phase G p) : G := w.val.2 * φ * w.val.2⁻¹

/-- Relative pitch, with empirical index `n` determined by the chosen lifts. -/
def phaseLeg (φ : G) (n : ℤ) (z : PhasePair G p) : TimeGroup G :=
  z.1.val * phaseStep p φ ^ n * z.2.val⁻¹

theorem phaseLeg_time (φ : G) (n : ℤ) (z : PhasePair G p) :
    (phaseLeg φ n z).1.toAdd =
      z.1.val.1.toAdd + n * logPrime p - z.2.val.1.toAdd := by
  simp [phaseLeg, phaseStep, sub_eq_add_neg]

theorem phaseLeg_swap (φ : G) (n : ℤ) (z : PhasePair G p) :
    phaseLeg φ (-n) z.swap = (phaseLeg φ n z)⁻¹ := by
  simp [phaseLeg, mul_assoc]

variable [TopologicalSpace G] [IsTopologicalGroup G]

@[fun_prop] theorem continuous_phaseFrob (φ : G) :
    Continuous (phaseFrob (p := p) φ) := by unfold phaseFrob; fun_prop

@[fun_prop] theorem continuous_phaseLeg (φ : G) (n : ℤ) :
    Continuous (phaseLeg (p := p) φ n) := by unfold phaseLeg; fun_prop

end

variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

def phaseMeasure : Measure (Phase G p) := (kappa G).comap Subtype.val

/-- Measure on phase pairs. -/
abbrev legMeasure : Measure (PhasePair G p) := (phaseMeasure G p).prod (phaseMeasure G p)

@[simp] theorem phaseMeasure_univ : phaseMeasure G p univ = ENNReal.ofReal (logPrime p) := by
  rw [phaseMeasure,
    (MeasurableEmbedding.subtype_coe (measurableSet_phaseSet G p)).comap_apply, image_univ,
    Subtype.range_coe]
  have H : MeasurePreserving (fun z => z.1.toAdd) (kappa G) volume :=
    preserving_toAdd.comp (measurePreserving_fst (ν := haarProb G))
  simpa using! H.measure_preimage (measurableSet_Ico (a := 0) (b := logPrime p)).nullMeasurableSet

instance : IsFiniteMeasure (phaseMeasure G p) := ⟨by simp⟩

@[simp] theorem phaseMeasure_real_univ : (phaseMeasure G p).real univ = logPrime p := by
  simp [Measure.real, (logPrime_pos p).le]

end OAI.NumberTheory.Langlands
