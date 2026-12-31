module

public import OAI.NumberTheory.Langlands.MeanBasic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.Convex.Cone.Extension

/-! # Mean via no-arbitrage criterion -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Mean

theorem of_no_arbitrage {Ω : Type*} (P : (Ω → ℝ) → Prop)
    (add : ∀ ⦃f g⦄, P f → P g → P (f + g))
    (mul : ∀ ⦃r : ℝ⦄, 0 ≤ r → ∀ ⦃f⦄, P f → P (fun x => r * f x))
    (nn : ∀ ⦃f⦄, (∀ x, 0 ≤ f x) → P f)
    (no : ∀ c, P (fun _ => c) → 0 ≤ c) :
    ∃ μ : Mean Ω, ∀ ⦃f⦄, HasBound f → P f → 0 ≤ μ f := by
  obtain ⟨x⟩ : Nonempty Ω := by
    by_contra! h
    exact (by norm_num : ¬ (0 : ℝ) ≤ -1) (no _ (nn (fun x => isEmptyElim x)))
  let B : Submodule ℝ (Ω → ℝ) := {
    carrier := {f | HasBound f}
    zero_mem' := HasBound.const (α := Ω) (0 : ℝ)
    add_mem' := fun {f g} hf hg => HasBound.add (f := f) (g := g) hf hg
    smul_mem' := fun r f hf => HasBound.const_mul (f := f) hf r
  }
  let C : PointedCone ℝ B := {
    carrier := {f | P f}
    zero_mem' := nn fun _ => le_rfl
    add_mem' := fun hf hg => add hf hg
    smul_mem' := fun r _ hf => mul r.2 hf
  }
  let k : ℝ →ₗ[ℝ] B := {
    toFun := fun r => ⟨fun _ => r, HasBound.const r⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  let π := ((LinearMap.proj x).comp B.subtype).toPMap k.range
  have hp : ∀ f : π.domain, (f : B) ∈ C → 0 ≤ π f := by
    rintro ⟨_,c,rfl⟩ h
    exact no c h
  have hd (f : B) : ∃ g : π.domain, (g : B) + f ∈ C := by
    obtain ⟨c,h⟩ := HasBound.lower (f := f.val) f.property
    exact ⟨⟨k (-c),-c,rfl⟩, nn fun x => (neg_add_cancel c).symm.trans_le (add_le_add le_rfl (h x))⟩
  obtain ⟨G,hk,hG⟩ := riesz_extension C π hp hd
  obtain ⟨G',he⟩ := G.exists_extend
  replace he (x) : G' x.val = G x := DFunLike.congr_fun he x
  have pos {f} (hf : HasBound f) (h : P f) : 0 ≤ G' f :=
    (hG ⟨f,hf⟩ h).trans_eq (he _).symm
  exact ⟨{
    toLinearMap := G'
    const' := fun c => (he (k c)).trans (hk ⟨_,c,rfl⟩)
    mono' := fun {f g} hf hg h => show G' f ≤ G' g from by
      rw [← sub_nonneg, ← map_sub]
      exact pos (hg.sub hf) (nn fun x => sub_nonneg.mpr (h x))
  }, @pos⟩

end OAI.NumberTheory.Langlands.Mean
