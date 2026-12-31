module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Pattern

/-!
# Putting a profile on the full group
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

variable {B : Base} {T : Tower B} {J : Type} {y : J}

namespace Pattern

open Analysis.Langlands

variable {p q : Pattern T y} {L M : T.Level}

theorem At.mono (h : p.At L) (hL : L ≤ M) : p.At M := by
  intro i a b e
  apply h
  replace e := congrArg (TimeGroup.map (Level.projOfLE hL)) e
  exact Prod.ext (by simpa using congrArg Prod.fst e)
    (by simpa using congrArg Prod.snd e)

theorem at_full : p.At .full := by
  intro i a b e
  exact congrArg (p.val i) e

theorem at_zero : (0 : Pattern T y).At L := fun _ _ _ _ => rfl

theorem At.neg (h : p.At L) : (-p).At L := by
  intro i a b e
  rw [neg_val, neg_val, h _ _ _ e]

theorem At.add (h : p.At L) (k : q.At L) : (p+q).At L := by
  intro i a b e
  rw [add_val, add_val, h _ _ _ e, k _ _ _ e]

theorem At.sub (h : p.At L) (k : q.At L) : (p-q).At L := h.add k.neg

theorem At.sup (h : p.At L) (k : q.At L) : (p ⊔ q).At L := by
  intro i a b e
  rw [sup_val, sup_val, h _ _ _ e, k _ _ _ e]

theorem At.inf (h : p.At L) (k : q.At L) : (p ⊓ q).At L := by
  intro i a b e
  rw [inf_val, inf_val, h _ _ _ e, k _ _ _ e]

theorem At.smul (h : p.At L) (r : ℝ) : (r • p).At L := fun i _ _ e =>
  congrArg (r * ·) (h i _ _ e)


open Set Function

variable (L) {x : {i // i ≠ y} → L.Z → ℝ}

/-- Bounded measurable profiles of bounded support at L give patterns at L. -/
theorem exists_at (h : ∀ i, IsSignal (x i)) :
    ∃ p : Pattern T y, p.At L ∧
      (∀ i z, p.val i z = x i (TimeGroup.map L.proj z)) ∧
      p.weight = ∑ᶠ i, ∫ z, x i z ∂kappa L.K := by
  have mp := TimeGroup.kappa_preserving _ L.proj_surjective
  refine ⟨⟨fun i => x i ∘ TimeGroup.map L.proj, ?_⟩, fun i _ _ e => congrArg (x i) e,
    fun _ _ => rfl, ?_⟩
  · intro i
    refine (h i).comp mp.measurable (.of_support_subset_isCompact
      (((h i).hasCompactSupport.image continuous_fst).prod isCompact_univ)
      (fun z hz => ⟨⟨TimeGroup.map L.proj z, ?_, rfl⟩, mem_univ _⟩))
    exact subset_closure (s := support (x i)) hz
  · unfold weight
    refine finsum_congr fun i => ?_
    change (∫ a, x i (TimeGroup.map L.proj a) ∂kappa T.K) = _
    rw [← mp.map_eq]
    exact (integral_map mp.measurable.aemeasurable
      (h i).measurable.aestronglyMeasurable).symm

end Pattern
end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
