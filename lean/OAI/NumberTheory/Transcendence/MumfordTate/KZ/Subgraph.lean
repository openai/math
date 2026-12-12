module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Defs
public import OAI.NumberTheory.Transcendence.Geo.SA.QE
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Signed subgraphs

For integrating a real-valued function that is not necessarily positive, it
is convenient to view the answer directly as one KZ integral, not as a
difference of volumes. The subgraph trick uses one extra variable `y`; we
integrate `2*y` between 0 and the square root (with analogous choice on
the negative part).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.KZ

open MeasureTheory Set
open OAI.NumberTheory.Transcendence.Geo

/-- Region for a signed subgraph. Integrating `2 * y` on this gives
the integral of `f`, including for negative values. -/
def signedRegion {X : Type*} (f : X → ℝ) : Set (ℝ × X) :=
  {p | p.1 ∈ Ioc (-Real.sqrt (-f p.2)) (Real.sqrt (f p.2))}

private theorem signedSlice (z : ℝ) :
    let g := (Ioc (-Real.sqrt (-z)) (Real.sqrt z)).indicator fun y => 2 * y
    Integrable g ∧ (∫ y, g y) = z ∧ (∫ y, ‖g y‖) = ‖z‖ := by
  intro g
  have h : (∫ y, g y) = z := by
    have hle : -Real.sqrt (-z) ≤ Real.sqrt z :=
      (neg_nonpos.mpr (Real.sqrt_nonneg _)).trans (Real.sqrt_nonneg _)
    unfold g
    rw [integral_indicator measurableSet_Ioc, integral_const_mul,
      ← intervalIntegral.integral_of_le hle, integral_id, neg_sq, Real.sq_sqrt', Real.sq_sqrt']
    rcases le_total z 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      ring
  refine ⟨(continuous_const.mul continuous_id').integrableOn_Ioc.integrable_indicator
    measurableSet_Ioc, h, ?_⟩
  simp only [Real.norm_eq_abs]
  rcases le_total z 0 with hz | hz
  · have hg (y) : |g y| = -g y := by
      apply abs_of_nonpos
      dsimp only [g]
      rw [Real.sqrt_eq_zero_of_nonpos hz, indicator_apply]
      split
      · rename_i hy
        exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) hy.2
      · exact le_rfl
    simp_rw [hg, integral_neg, h, abs_of_nonpos hz]
  · have hg (y) : |g y| = g y := by
      apply abs_of_nonneg
      dsimp only [g]
      rw [Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr hz), neg_zero]
      exact indicator_nonneg (fun _ hy => mul_nonneg (by norm_num) hy.1.le) _
    simp_rw [hg, h, abs_of_nonneg hz]

theorem signedRegion_integral {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {f : X → ℝ}
    (hi : Integrable f μ) (hm : MeasurableSet (signedRegion f)) :
    let g : ℝ × X → ℝ := (signedRegion f).indicator fun p => 2 * p.1
    Integrable g (volume.prod μ) ∧ (∫ p, g p ∂volume.prod μ) = ∫ x, f x ∂μ := by
  intro g
  have hig : Integrable g (volume.prod μ) := by
    apply (integrable_prod_iff' ?_).2
    · refine ⟨Filter.Eventually.of_forall (fun x => (signedSlice (f x)).1), ?_⟩
      exact hi.norm.congr (Filter.Eventually.of_forall fun x => (signedSlice (f x)).2.2.symm)
    · exact ((measurable_const.mul measurable_fst).indicator hm).aestronglyMeasurable
  refine ⟨hig, ?_⟩
  rw [integral_prod_symm g hig]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => (signedSlice (f x)).2.1)

private abbrev DomainCode (n : ℕ) :=
  List (List (MvPolynomial (Fin n) realAlg × Bool))

private def denotes {n : ℕ} (d : DomainCode n) : Set (Fin n → ℝ) :=
  (Presentation.mk d 0 1).domain

private def DNFDom {n : ℕ} (s : Set (Fin n → ℝ)) : Prop :=
  ∃ d, denotes d = s

variable {n : ℕ}

private theorem DNFDom.union {s t : Set (Fin n → ℝ)} (hs : DNFDom s) (ht : DNFDom t) :
    DNFDom (s ∪ t) := by
  obtain ⟨a, rfl⟩ := hs
  obtain ⟨b, rfl⟩ := ht
  exact ⟨a ++ b, by
    ext
    simp only [mem_union, denotes, Presentation.domain, Set.mem_ofPred_eq, List.mem_append,
      or_and_right, exists_or]⟩

private theorem DNFDom.inter {s t : Set (Fin n → ℝ)} (hs : DNFDom s) (ht : DNFDom t) :
    DNFDom (s ∩ t) := by
  obtain ⟨a, rfl⟩ := hs
  obtain ⟨b, rfl⟩ := ht
  refine ⟨a.flatMap (fun i => b.map (i ++ ·)), ?_⟩
  ext
  simp only [denotes, Presentation.domain, Set.mem_ofPred_eq, List.mem_flatMap, List.mem_map,
    mem_inter_iff]
  constructor
  · rintro ⟨_, ⟨i, hi, j, hj, rfl⟩, h⟩
    exact ⟨⟨i, hi, fun _ hu => h _ (List.mem_append_left _ hu)⟩,
      ⟨j, hj, fun _ hu => h _ (List.mem_append_right _ hu)⟩⟩
  · rintro ⟨⟨i, hi, his⟩, ⟨j, hj, hjs⟩⟩
    exact ⟨_, ⟨i, hi, j, hj, rfl⟩, fun _ hu => (List.mem_append.mp hu).elim (his _) (hjs _)⟩

private theorem dnf_of_qf {p : (Fin n → ℝ) → Prop}
    (h : SA.QF (algebraMap realAlg ℝ) p) :
    DNFDom {x | p x} ∧ DNFDom {x | ¬p x} := by
  induction h with
  | pos f =>
    refine ⟨⟨[[(f, true)]], ?_⟩, ⟨[[(f, false)]], ?_⟩⟩ <;>
      ext <;> simp [denotes, Presentation.domain, MvPolynomial.aeval_def]
  | and _ _ ihp ihq =>
    refine ⟨ihp.1.inter ihq.1, ?_⟩
    simpa only [not_and_or] using! ihp.2.union ihq.2
  | not _ ih => simpa using ih.symm

/-- Conversion from a semialgebraic domain to KZ input syntax. -/
theorem exists_presentation {s : Set (Fin n → ℝ)}
    (hs : SA.QF (algebraMap realAlg ℝ) (fun x => x ∈ s))
    (p q : MvPolynomial (Fin n) realAlg) :
    ∃ P : Presentation n, P.domain = s ∧ P.numerator = p ∧ P.denominator = q := by
  obtain ⟨d, hd⟩ := (dnf_of_qf hs).1
  exact ⟨⟨d, p, q⟩, hd, rfl, rfl⟩

/-- Reduce semialgebraic integrals to rational-integrand KZ presentations.
One extra variable suffices even for signed integrals. -/
theorem isRealPeriodIn_signedRegion (f : (Fin n → ℝ) → ℝ)
    (hi : Integrable f) (hm : MeasurableSet (signedRegion f))
    (hq : SA.QF (algebraMap realAlg ℝ)
      (fun x : Fin (n+1) → ℝ => (x 0, fun i => x ((0 : Fin (n+1)).succAbove i)) ∈ signedRegion f)) :
    IsRealPeriodIn (n+1) (∫ x, f x) := by
  let e := MeasurableEquiv.piFinSuccAbove (n := n) (fun _ => ℝ) 0
  have he : MeasurePreserving e volume (volume.prod volume) :=
    measurePreserving_piFinSuccAbove _ _
  let s := e ⁻¹' signedRegion f
  have hms : MeasurableSet s := hm.preimage e.measurable
  let g := (signedRegion f).indicator (fun p => 2 * p.1)
  obtain ⟨P, hd, hp, hq⟩ := exists_presentation (s := s) hq (2 * MvPolynomial.X 0) 1
  have hPf : P.integrand = fun x => 2 * x 0 := by
    ext x
    simp [Presentation.integrand, hp, hq]
  have hPg : s.indicator P.integrand = g ∘ e := by
    rw [hPf]
    rfl
  refine ⟨P, ⟨hq.symm ▸ one_ne_zero, ?_⟩, ?_⟩
  · rw [hd, ← integrable_indicator_iff hms, hPg, he.integrable_comp_emb e.measurableEmbedding]
    exact (signedRegion_integral hi hm).1
  · rw [Presentation.value, hd, ← integral_indicator hms, hPg]
    exact (he.integral_comp e.measurableEmbedding g).trans (signedRegion_integral hi hm).2

end OAI.NumberTheory.Transcendence.KZ
