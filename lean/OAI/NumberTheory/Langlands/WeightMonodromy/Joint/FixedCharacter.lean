module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Joint.GradedLaw.Graded
import OAI.NumberTheory.Langlands.FRep.FRepExact
import OAI.NumberTheory.Langlands.FRep.FRepDensity
import OAI.NumberTheory.Langlands.FRep.Continuous
import OAI.NumberTheory.Langlands.UDual.Schur
import OAI.NumberTheory.Langlands.FRep.UnitaryCriterion
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Reduction of joint estimate to irreducible continuous characters

First, if a linear combination of distinct simple characters with nonzero
coefficients is continuous, the simple representations appearing are
continuous. Use simultaneous density: multiplying by a suitable element
of the group algebra and extending by linearity isolates any desired
matrix coefficient. Second, the main term for a simple character in the
joint estimate uses its integral, which vanishes for nontrivial simple
characters by orthogonality.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Joint

open MeasureTheory.Langlands

open _root_.MeasureTheory PNT

variable {K : Type} [Group K]


private theorem span_simple :
    Submodule.span ℂ (Set.range (FRep.char (k := ℂ) (G := K))) ≤
      Submodule.span ℂ {p | ∃ X : FRep ℂ K, X.Simple ∧ X.char = p} := by
  apply Submodule.span_le.mpr
  rintro _ ⟨Y, rfl⟩
  induction Y using FRep.ses_induction with
  | zero X h =>
    rw [((FRep.iso_zero_iff X).mpr h).char, FRep.char_zero]
    exact Submodule.zero_mem _
  | step X Y Z e hs ih =>
    rw [e.char]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨_, hs, rfl⟩) ih

variable [TopologicalSpace K] [IsTopologicalGroup K]

section
variable {I : Type} [Fintype I] (X : I → FRep ℂ K) (c : I → ℂ)
  (hs : ∀ i, (X i).Simple) (hn : Pairwise fun i j => ¬(X i).Iso (X j))
  (h : Continuous (∑ i, c i • (X i).char))
include hs hn h

private theorem translated (A : ∀ i, Module.End ℂ (X i)) :
    Continuous (fun g => ∑ i, c i * LinearMap.trace ℂ _ (A i * (X i).ρ g)) := by
  have hm := (FRep.span_range_simple X hs hn).ge (Submodule.mem_top (x := A))
  induction hm using Submodule.span_induction with
  | mem A ha =>
    obtain ⟨g, rfl⟩ := ha
    apply (h.comp (continuous_id'.const_mul g)).congr
    intro k
    simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, FRep.char, map_mul]
    rfl
  | zero => simpa using (continuous_const (y := (0 : ℂ)) (X := K))
  | add A B _ _ ih jh =>
    simp only [Pi.add_apply, add_mul, map_add, mul_add, Finset.sum_add_distrib]
    exact ih.add jh
  | smul a A _ ih =>
    simp only [Pi.smul_apply, smul_mul_assoc, map_smul, mul_smul_comm, ← Finset.smul_sum]
    exact ih.const_mul a

private theorem continuous_term (i : I) (hi : c i ≠ 0) : (X i).IsContinuous := by
  classical
  intro x f
  let A : ∀ j, Module.End ℂ (X j) := Pi.single i (f.smulRight x)
  refine ((translated X c hs hn h A).const_mul (c i)⁻¹).congr fun g => ?_
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _), inv_mul_cancel_left₀ hi]
  · rw [show A i = f.smulRight x from Pi.single_eq_same ..]
    exact LinearMap.trace_smulRight (f.comp ((X i).ρ g)) x
  · intro j _ hji
    rw [show A j = 0 from Pi.single_eq_of_ne hji _, zero_mul, map_zero, mul_zero]

end

theorem continuous_expansion (p : K → ℂ) (hc : Continuous p)
    (hm : p ∈ Submodule.span ℂ (Set.range FRep.char)) :
    ∃ (I : Type) (_ : Fintype I) (X : I → FRep ℂ K) (c : I → ℂ),
      (∀ i, (X i).Simple) ∧ (∀ i, (X i).IsContinuous) ∧ p = ∑ i, c i • (X i).char := by
  obtain ⟨u, hu, hpu⟩ := Submodule.mem_span_set.mp (span_simple hm)
  choose X hs hX using fun i : u.support => hu i.property
  let c (i : u.support) := u i
  have hp : p = ∑ i, c i • (X i).char := by
    rw [← hpu, Finsupp.sum, ← Finset.sum_attach]
    simp [hX, c]
  have hn : Pairwise fun i j => ¬(X i).Iso (X j) :=
    fun {i j} hij he => hij (Subtype.ext (by rw [← hX, ← hX, he.char]))
  refine ⟨_, _, X, c, hs, fun i => ?_, hp⟩
  exact continuous_term X c hs hn (hp ▸ hc) i (Finsupp.mem_support_iff.mp i.property)

variable [CompactSpace K]

section
variable [MeasurableSpace K] [BorelSpace K]

omit [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K] in
private theorem dual_char {P : FRep ℂ K} (hs : P.Simple) (hc : P.IsContinuous) :
    ∃ x : UDual K, x.char = P.char := by
  obtain ⟨X, e⟩ := hc.unitary
  have h := X.cl_iso.trans e.symm
  refine ⟨⟨X.cl, h.simple.mpr hs⟩, ?_⟩
  exact X.cl.urep.char_rep.symm.trans h.char

private theorem integral_zero {P : FRep ℂ K} (hs : P.Simple) (hc : P.IsContinuous)
    (h : P.char ≠ 1) : (∫ k, P.char k ∂haarProb K) = 0 := by
  classical
  obtain ⟨x, hx⟩ := dual_char hs hc
  obtain ⟨y, hy⟩ := dual_char (K := K) FRep.simple_one FRep.isContinuous_one
  rw [FRep.char_one] at hy
  have hne : x ≠ y := by rintro rfl; exact h (hx.symm.trans hy)
  simpa [hx, hy, hne] using x.char_orthonormal y

end

open Filter

/-- For a cofinite set, it suffices to have prime laws (without restriction to
that set) for constants and nontrivial irreducible continuous characters. -/
theorem fixedCharacterLaw_of_simple {g : ErrorGrade} {F : Type} [Field F] [NumberField F]
    {s : Set (FinPlace F)} (hs : s ∈ cofinite) (k : FinPlace F → K)
    (hone : GradedLaw g (ideals F) 1 1)
    (h : ∀ (P : FRep ℂ K), P.Simple → P.IsContinuous → P.char ≠ 1 →
      GradedLaw g (ideals F) (P.char ∘ k) 0) :
    CharacterLaw g s k := by
  let := borel K
  let : BorelSpace K := ⟨rfl⟩
  intro p hp hm
  suffices hh : GradedLaw g (ideals F) (p ∘ k) (∫ a, p a ∂haarProb K) by
    refine GradedLaw.interval_estimate (hh.congr ?_)
    exact (eventually_mem_set.mpr hs).mono fun i hi => (s.indicator_of_mem hi _).symm
  obtain ⟨I, _, X, c, hX, hc, rfl⟩ := continuous_expansion p hp hm
  have law (i : I) :
      GradedLaw g (ideals F) ((X i).char ∘ k) (∫ a, (X i).char a ∂haarProb K) := by
    by_cases hi : (X i).char = 1
    · rw [hi]
      simpa using hone
    · rw [integral_zero (hX i) (hc i) hi]
      exact h _ (hX i) (hc i) hi
  have law_sum := GradedLaw.sum (fun i (_ : i ∈ Finset.univ) => (law i).smul (c i))
  have hi (i : I) : Integrable (c i • (X i).char) (haarProb K) :=
    (((hc i).continuous_char.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).smul (c i))
  simp only [Finset.sum_apply]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp only [Pi.smul_apply, integral_smul]
  refine law_sum.congr (Eventually.of_forall (fun v => ?_))
  simp only [Finset.sum_apply, Function.comp_apply, Pi.smul_apply]

end OAI.NumberTheory.Langlands.WeightMonodromy.Joint
