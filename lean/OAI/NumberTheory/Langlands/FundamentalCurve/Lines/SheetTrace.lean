module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Lines.DepthLaw.AddressFound
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.IdempotentTrace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage
import OAI.NumberTheory.Langlands.SheetBox

/-!
From the sheet tensor rule, box depth laws.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Lines

open _root_.MeasureTheory TimeGroup ArithmeticIntersections Arith
open scoped Ac

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [Group G]
  [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]
  {R : Arith} (L : Lines G R)
  (iso : ∀ p q, IsoA (L.sheet (p ⊓ q)) (L.sheet p ⊗ₒ L.sheet q))

private def idem (p) : IsoA (L.sheet p) (L.sheet p ⊗ₒ L.sheet p) := by
  simpa only [inf_idem] using iso p p

variable {U : Profile.Cell G} {hU : 0 < U.size} (e : (L.box U hU).Eval)

include iso

private def trunc (U : Profile.Cell G) (hU : 0 < U.size) {s : ℝ} (hs : 0 ≤ s) (p) :
    IsoA (L.sheet (p ⊓ U.layer s)) ((L.box U hU).reduce (-s) 0 (L.sheet p)) :=
  (iso ..).trans ((IsoA.refl _).tensor (L.sheetBox U hU hs))

variable [SlopeTensor R]

omit iso [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] in
private lemma close {s : ℝ} {p : Profile G} (hp : ∀ z, p z ≤ s) :
    p ⊓ U.layer s = p.restrict U.measurableSet_coe := by
  apply Profile.ext
  intro z
  change min (p z) (U.layer s z) = _
  rw [U.coe_layer, p.coe_restrict]
  by_cases h : z ∈ (U : Set _)
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h,
      min_eq_left ((hp z).trans (le_max_left ..))]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
    exact min_eq_right (p.nonneg z)

private lemma trace_cut {s : ℝ} (hs : 0 ≤ s) (p : Profile G) (hp : ∀ z, p z ≤ s) (t) :
    e.trace (L.sheet (p.restrict U.measurableSet_coe)) t =
      e.trace (L.sheet p) (min t s) := by
  rw [← close hp, e.trace_iso (L.trunc iso U hU hs p), e.trace_reduce,
    zero_sub, neg_neg]

private lemma done {s : ℝ} (hs : 0 ≤ s) (p : Profile G) (hp : ∀ z, p z ≤ s) :
    e.Done (L.sheet p) s := by
  refine iSup_le fun t => ENNReal.ofReal_le_ofReal ?_
  rcases le_total t s with ht|ht
  · exact e.trace_mono _ ht
  · have h₁ := L.trace_cut iso e hs p hp t
    have h₂ := L.trace_cut iso e (hs.trans ht) p (fun z => (hp z).trans ht) t
    rw [min_eq_right ht] at h₁
    rw [min_self] at h₂
    exact (h₂.symm.trans h₁).le

private lemma dep {s : ℝ} (hs : 0 ≤ s) (p : Profile G) (hp : ∀ z, p z ≤ s) :
    L.depth e p = e.trace (L.sheet p) s := by
  rw [depth, (L.done iso e hs p hp).loss, ENNReal.toReal_ofReal (e.trace_nonneg ..)]

omit iso [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] in
private lemma bound (p : Profile G) : ∃ s : ℝ, 0 ≤ s ∧ ∀ z, p z ≤ s := by
  obtain ⟨s,hs⟩ := p.bdd
  exact ⟨max s 0, le_max_right .., fun z =>
    le_trans (le_trans (le_abs_self _) (hs z)) (le_max_left ..)⟩

public theorem depthLaw (U) (hU) : L.DepthLaw U hU where
  continuous p := by
    obtain ⟨s,hs,hp⟩ := bound p
    exact (Place.Eval.continuous_trace (L.box U hU) (L.sheet p) s).congr
      (fun e => (L.dep iso e hs p hp).symm)
  layer e {s} hs := by
    have h : ∀ z, U.layer s z ≤ s := by
      intro z
      rw [U.coe_layer]
      by_cases hz : z ∈ (U : Set _)
      · rw [Set.indicator_of_mem hz, max_eq_left hs]
      · rwa [Set.indicator_of_notMem hz]
    have hw : width (-s) 0 = s := by rw [width, zero_sub, neg_neg, max_eq_left hs]
    have hk := (L.box U hU).killed_window (-s) 0
    rw [hw] at hk
    rw [L.dep iso e hs _ h, e.trace_iso (L.sheetBox U hU hs),
      e.trace_eq_len hk, e.len_window, hw]
  inf e p q := by
    obtain ⟨s,hs,h⟩ := bound (p ⊔ q)
    have hp : ∀ z, p z ≤ s := fun z => le_trans (le_max_left ..) (h z)
    have hq : ∀ z, q z ≤ s := fun z => le_trans (le_max_right ..) (h z)
    rw [L.dep iso e hs p hp, L.dep iso e hs q hq,
      L.dep iso e hs (p ⊓ q) (fun z => le_trans (min_le_left ..) (hp z)),
      e.trace_iso (iso ..)]
    exact e.trace_tensor_idempotent (L.idem iso p) (L.idem iso q) _
  mean p := by
    obtain ⟨s,hs,hp⟩ := bound p
    have he : (fun e : (L.box U hU).Eval => L.depth e p) =
        (fun e => e.len ((L.box U hU).reduce (-s) 0 (L.sheet p))) :=
      funext fun e => L.dep iso e hs p hp
    rw [he, (L.box U hU).integral_len ((L.box U hU).isLocal_reduce ..),
      Place.len, L.weight_box, mul_div_cancel₀ _ hU.ne',
      ← R.deg_iso (L.trunc iso U hU hs p), L.deg_sheet, close hp, Profile.mass_restrict]
  trace e p t := by
    obtain ⟨s,hs,hp⟩ := bound p
    rw [L.dep iso e hs p hp]
    exact e.trace_eq_min_of_idempotent (L.idem iso p) (L.done iso e hs p hp) t

end OAI.NumberTheory.Langlands.FundamentalCurve.Lines
