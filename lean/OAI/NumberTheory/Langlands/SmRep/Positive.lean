module

public import OAI.NumberTheory.Langlands.SmRep.DualBasic
public import OAI.NumberTheory.Langlands.SmRep.Conjugate

/-!
# Unitarizability via positive pairings
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

open scoped ComplexConjugate

variable [IsTopologicalGroup G] {π : SmRep G}

/-- The real part is positive definite. -/
def Hom.Positive (f : π.conjugate.Hom π.dual) : Prop :=
  ∀ x : π, x ≠ 0 → 0 < (f.pairing (π.bar x) x).re

def innerHom (π : SmRep G) (c : InnerProductSpace.Core ℂ π)
    (hc : ∀ g x y, c.inner (π.ρ g x) (π.ρ g y) = c.inner x y) :
    π.conjugate.Hom π.dual :=
  Hom.ofPairing _ _
    { toFun := fun x =>
        { toFun := c.inner (π.unbar x)
          map_add' := fun _ _ => InnerProductSpace.Core.inner_add_right ..
          map_smul' := fun _ _ => InnerProductSpace.Core.inner_smul_right .. }
      map_add' := fun _ _ => LinearMap.ext fun _ => c.add_left _ _ _
      map_smul' := fun r x => LinearMap.ext fun y =>
        show c.inner (conj r • π.unbar x) y = r * c.inner (π.unbar x) y by
          rw [c.smul_left, starRingEnd_self_apply] }
    (fun g x y => hc g (π.unbar x) y)

lemma pairing_innerHom (c : InnerProductSpace.Core ℂ π) (hc) (x y) :
    (π.innerHom c hc).pairing x y = c.inner (π.unbar x) y := rfl

lemma positive_innerHom (c : InnerProductSpace.Core ℂ π) (hc) :
    (π.innerHom c hc).Positive := by
  intro x hx
  rw [pairing_innerHom, unbar_bar]
  refine lt_of_le_of_ne' (c.re_inner_nonneg x) (fun e => hx (c.definite x ?_))
  exact Complex.ext e (InnerProductSpace.Core.inner_self_im (𝕜 := ℂ) x)

lemma Unitarizable.positive (h : π.Unitarizable) : ∃ f : π.conjugate.Hom π.dual, f.Positive :=
  let ⟨c,hc⟩ := h
  ⟨_,positive_innerHom c hc⟩

namespace Hom.Positive

variable {f : π.conjugate.Hom π.dual}

lemma nonneg (h : f.Positive) (x : π) : 0 ≤ (f.pairing (π.bar x) x).re := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (h _ hx).le

lemma unitarizable (h : f.Positive) : π.Unitarizable := by
  let c : InnerProductSpace.Core ℂ π :=
    { inner := fun x y => f.pairing (π.bar x) y + conj (f.pairing (π.bar y) x)
      conj_inner_symm := by intros; rw [map_add, starRingEnd_self_apply, add_comm]
      re_inner_nonneg := fun x => add_nonneg (h.nonneg x) (h.nonneg x)
      definite := fun x hx => by
        by_contra ne
        exact (add_pos (h x ne) (h x ne)).ne' (congrArg Complex.re hx)
      add_left := by intros; simp; abel
      smul_left := by intros; simp [map_smulₛₗ, mul_add] }
  refine ⟨c, fun g x y => ?_⟩
  change f.pairing _ _ + conj (f.pairing _ _) = _
  rw [bar_ρ, bar_ρ, pairing_invariant, pairing_invariant]
  rfl

lemma injective (h : f.Positive) : Function.Injective f := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y,rfl⟩ := π.bar.surjective x
  by_contra ne
  exact (h y (fun he => ne (by rw [he,map_zero]))).ne' (by simp [pairing_apply,hx])

lemma flip_injective (h : f.Positive) : Function.Injective f.flip := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra ne
  exact (h x ne).ne' (by rw [pairing_apply, ← eval_flip, hx]; simp)

lemma comp {σ : SmRep G} (h : f.Positive) {i : σ.Hom π} (hi : Function.Injective i) :
    (i.dual.comp (f.comp i.conjugate)).Positive :=
  fun _ hx => h _ ((map_ne_zero_iff _ hi).mpr hx)

end Hom.Positive

end OAI.NumberTheory.Langlands.SmRep
