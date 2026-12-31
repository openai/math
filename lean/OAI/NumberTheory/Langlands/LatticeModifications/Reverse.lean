module

public import OAI.NumberTheory.Langlands.LatticeModifications.StepQuot
public import OAI.NumberTheory.Langlands.LatticeModifications.StepsScale
public import OAI.NumberTheory.Langlands.HasRankExact

/-!
# Reversing a modification

Comparisons of step quotients in a pair of mutually reverse steps.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {R B : Type} [CommRing R] [CommRing B]
variable {V : Type} [AddCommGroup V] [Module R V]
variable {z : R} {π : R →+* B} {n r : ℕ} {L M : Submodule R V}

open scoped Pointwise

/-- The quotient of the second step is the subbundle of the first. -/
def stepQuotReverse (H : Leg z π) (hle : M ≤ L) :
    StepQuot π M (z • L) ≃ₗ[B] stepKernel π L M :=
  stepQuotEquiv H (((toChange π L).comp (Submodule.inclusion hle)).codRestrict _
    (fun x ↦ change_mem_stepKernel x.2))
    (by
      rintro ⟨x, hx⟩
      obtain ⟨y, hy, rfl⟩ := (mem_stepKernel H).mp hx
      exact ⟨⟨y, hy⟩, rfl⟩)
    (by
      intro x
      rw [← Subtype.coe_inj]
      change toChange π L _ = 0 ↔ _
      rw [H.change_eq_zero]
      exact ⟨fun ⟨y,e⟩ ↦ ⟨y, y.2, congrArg Subtype.val e⟩,
        fun ⟨y,hy,e⟩ ↦ ⟨⟨y,hy⟩, Subtype.ext e⟩⟩)

@[simp]
lemma stepQuotReverse_apply (H : Leg z π) (hle : M ≤ L) (x : M) :
    (stepQuotReverse H hle (stepQuot π M (z • L) x) : Change π L) =
      toChange π L ⟨x, hle x.2⟩ := by
  rw [stepQuotReverse, stepQuotEquiv_apply]
  rfl

section
variable (H : Leg z π) (hz : Function.Injective (fun x : V ↦ z • x))
    (hs : L ≤ divide z M)

/-- The quotient of the first step is the subbundle of the second,
using the generator `z` to trivialize the normal line. -/
def stepQuotUp (H : Leg z π) (hz : Function.Injective (fun x : V ↦ z • x))
    (hs : L ≤ divide z M) :
    StepQuot π L M ≃ₗ[B] stepKernel π M (z • L) :=
  stepQuotEquiv H
    (((toChange π M).comp (((LinearMap.lsmul R V z).comp L.subtype).codRestrict M
      (fun x ↦ hs x.2))).codRestrict _ (fun x ↦ change_mem_stepKernel ⟨x,x.2,rfl⟩))
    (by
      rintro ⟨x, hx⟩
      obtain ⟨⟨y,hy⟩, hy', rfl⟩ := (mem_stepKernel H).mp hx
      change y ∈ z • L at hy'
      obtain ⟨w, hw, rfl⟩ := hy'
      exact ⟨⟨w,hw⟩, rfl⟩)
    (by
      intro x
      rw [← Subtype.coe_inj]
      change toChange π M ⟨z • (x : V), hs x.2⟩ = 0 ↔ _
      rw [H.change_eq_zero]
      refine ⟨?_, fun hx ↦ ⟨⟨x,hx⟩, rfl⟩⟩
      rintro ⟨y, hy⟩
      have : (y : V) = x := hz (congrArg Subtype.val hy)
      rw [← this]
      exact y.2)

@[simp]
lemma stepQuotUp_apply (x : L) :
    (stepQuotUp H hz hs (stepQuot π L M x) : Change π M) =
      toChange π M ⟨z • (x : V), hs x.2⟩ := by
  rw [stepQuotUp, stepQuotEquiv_apply]
  rfl

end

namespace IsModification

lemma hasRank_stepKernel (h : IsModification z π r L M) (hl : HasRank R L n) :
    HasRank B (stepKernel π L M) (n-r) :=
  (hl.baseChange (isBC_toChange π L)).of_quotient h.hasRank

lemma reverse (h : IsModification z π r L M) (H : Leg z π) (hl : HasRank R L n) :
    IsModification z π (n-r) M (z • L) where
  le := h.smul_le
  smul_mem x hx := ⟨x, h.le hx, rfl⟩
  hasRank := (h.hasRank_stepKernel hl).equiv (stepQuotReverse H h.le).symm

lemma reverseDivide (h : IsModification z π r L M) (H : Leg z π) (hl : HasRank R L n)
    (hz : Function.Bijective (fun x : V ↦ z • x)) :
    IsModification z π (n-r) (divide z M) L where
  le := h.le_divide
  smul_mem _ hx := h.le hx
  hasRank := by
    have hs : divide z M ≤ divide z L := fun _ hx ↦ h.le hx
    refine HasRank.equiv ?_ (stepQuotUp H hz.1 hs).symm
    rw [smul_divide hz.2]
    exact h.hasRank_stepKernel hl

end IsModification
end OAI.NumberTheory.Langlands.LatticeModifications
