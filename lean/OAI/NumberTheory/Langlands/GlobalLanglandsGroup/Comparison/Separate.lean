module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Chars
public import OAI.NumberTheory.Langlands.MerBasic
public import OAI.NumberTheory.Langlands.Place.WithInfinite
import OAI.NumberTheory.Langlands.HeckeCharacterProduct

/-!
# Localizing a comparison of gamma divisors

Paper 6 pu:main. Suppose that, for sufficiently large finite sets of places, we
have a comparison *summed* over the set. This holds also when twisting by a
Hecke character — provided we include any finite places where the character
ramifies. Additionally suppose that at these new places there is local comparison
for the twisted data anyway.

We can then separate places by global character approximation. The trick is to
approximate with exact matching at the place being examined, while shifting
slightly but definitely away from zero at every other place of the original set.
Since divisors are discrete, the summed comparison then sees, at the chosen
argument, only the chosen place.
-/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open Langlands

open Filter Topology Langlands.Place

variable {F : Type} [Field F] [NumberField F]

/-- A system of comparison hypotheses for a discrepancy `δ`, a local meromorphic unit
depending on local character (only its divisor matters). -/
structure Comparison
    (Good : FinPlace F → Prop)
    (δ : ∀ v : Place F, LocalChar v.Comp → MerUnits) : Prop where
  often : ∀ᶠ v in cofinite, Good v
  shift (v) (t : ℝ) (s) :
    (δ v (.normPow _ (t * Complex.I))).ord s = (δ v 1).ord (s + t * Complex.I)
  total (ψ : HeckeChar F) : ψ.IsUnitary → ∀ S : Finset (FinPlace F),
    (∀ v ∉ S, Good v ∧ (ψ.localComponent v.toPlace).Unramified) →
    ∀ s, ∑ v ∈ withInfinite S, (δ v (ψ.localComponent v)).ord s = 0
  ram (v : FinPlace F) : Good v → ∀ χ : LocalChar v.Comp, χ.IsUnitary →
    ¬χ.Unramified → ∀ s, (δ v.toPlace χ).ord s = 0

namespace Comparison

variable {Good : FinPlace F → Prop} {δ : ∀ v : Place F, LocalChar v.Comp → MerUnits}
  (C : Comparison Good δ)

include C in
/-- Sum over `S` even if ψ ramifies elsewhere. -/
lemma sum (ψ : HeckeChar F) (hψ : ψ.IsUnitary) (S : Finset (FinPlace F))
    (hS : ∀ v ∉ S, Good v) (s : ℂ) :
    ∑ v ∈ withInfinite S, (δ v (ψ.localComponent v)).ord s = 0 := by
  classical
  have hf : Set.Finite {v : FinPlace F | ¬(ψ.localComponent v.toPlace).Unramified} :=
    ψ.eventually_unramified_finite
  let T := S ∪ hf.toFinset
  have g (v) (hv : v ∉ T) : Good v ∧ (ψ.localComponent v.toPlace).Unramified := by
    simp only [T, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      not_or, not_not] at hv
    exact ⟨hS _ hv.1, hv.2⟩
  rw [← C.total ψ hψ T g s]
  refine Finset.sum_subset (withInfinite_mono Finset.subset_union_left) ?_
  rintro (v|v) hv hn
  · rw [finite_mem_withInfinite] at hv hn
    have hr := (Finset.mem_union.mp hv).resolve_left hn
    exact C.ram v (hS v hn) _ (hψ.localComponent _) (hf.mem_toFinset.mp hr) s
  · exact (hn (infinite_mem_withInfinite S v)).elim

include C in
lemma avoid (U : Finset (Place F)) (s : ℂ) :
    ∃ r : ℝ, 0 < r ∧ ∀ v ∈ U, ∀ t : ℝ, 0 < t → t < r →
      (δ v (.normPow _ (t * Complex.I))).ord s = 0 := by
  have h : ∀ᶠ z in 𝓝[≠] s, ∀ v ∈ U, (δ v 1) z ≠ 0 :=
    (eventually_all_finset U).mpr (fun _ _ ↦ MerUnits.eventually_ne_zero _ _)
  obtain ⟨r, hr, hz⟩ := Metric.mem_nhdsWithin_iff.mp h
  refine ⟨r, hr, fun v hv t ht ht' ↦ ?_⟩
  rw [C.shift, MerUnits.ord_eq_zero_iff]
  refine hz ⟨?_, ?_⟩ v hv
  · rwa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  · intro e
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') Complex.I_ne_zero
      (add_eq_left.mp e)

/-- A Hecke character that separates one place from the others. -/
lemma separator (hExt : CharacterExtension F) (U : Finset (Place F))
    (v : Place F) (hv : v ∈ U) (χ : LocalChar v.Comp) (hχ : χ.IsUnitary)
    (r : ℝ) (hr : 0 < r) :
    ∃ ψ : HeckeChar F, ψ.IsUnitary ∧ ψ.localComponent v = χ ∧
      ∀ w ∈ U, w ≠ v → ∃ t : ℝ, 0 < t ∧ t < r ∧
        ψ.localComponent w = LocalChar.normPow _ (t * Complex.I) := by
  classical
  let a := r / 2
  let θ := Function.update (fun w : Place F ↦ LocalChar.normPow w.Comp (a * Complex.I)) v χ
  have hθ (w) : (θ w).IsUnitary := by
    unfold θ
    rcases eq_or_ne w v with rfl|h
    · rwa [Function.update_self]
    rw [Function.update_of_ne h]
    intro x
    rw [LocalChar.norm_normPow]
    simp
  obtain ⟨ψ, u, e, g⟩ := hExt.approx U θ hθ v hv a (half_pos hr)
  refine ⟨ψ, u, e.trans (Function.update_self ..), fun w hw hw' ↦ ?_⟩
  obtain ⟨t, ht, h⟩ := g w hw
  obtain ⟨lo, hi⟩ := abs_lt.mp ht
  refine ⟨a+t, ?_, ?_, ?_⟩
  · exact neg_lt_iff_pos_add'.mp lo
  · exact (add_lt_add_right hi a).trans_eq (add_halves _)
  · rw [h, Complex.ofReal_add, add_mul, LocalChar.normPow_add]
    unfold θ
    rw [Function.update_of_ne hw']

include C in
/-- Localize the comparison down to a single place and character. -/
theorem isolate (hExt : CharacterExtension F)
    (v : Place F) (χ : LocalChar v.Comp) (hχ : χ.IsUnitary) (s : ℂ) :
    (δ v χ).ord s = 0 := by
  have hf : Set.Finite {v | ¬Good v} := C.often
  obtain ⟨S, hS, hv⟩ := ((eventually_ge_atTop hf.toFinset).and
    (tendsto_withInfinite.eventually (eventually_finset_mem_atTop v))).exists
  have hg (w) (hw : w ∉ S) : Good w := by
    by_contra h
    exact hw (hS (hf.mem_toFinset.mpr h))
  obtain ⟨r, hr, ha⟩ := C.avoid (withInfinite S) s
  obtain ⟨ψ, u, e, g⟩ := separator hExt _ v hv χ hχ r hr
  rw [← C.sum ψ u S hg s, Finset.sum_eq_single_of_mem v hv, e]
  intro w hw hw'
  obtain ⟨t, lo, hi, h⟩ := g w hw hw'
  rw [h]
  exact ha w hw t lo hi

end Comparison

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
