module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import OAI.NumberTheory.Langlands.Submodule

/-!
# More lemmas on semilinear images
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {R S : Type} [CommRing R] [CommRing S] {σ : R →+* S}
variable {M M' : Type} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module S M']
variable {N N' : Type} [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module S N']


variable {f : M →ₛₗ[σ] M'} {p q : Submodule R M} {p' : Submodule S M'}

lemma spanMap_restrict_map (h : ∀ x ∈ p, f x ∈ p') (k : Submodule R p) :
    (spanMap (f.restrict h) k).map p'.subtype = spanMap f (k.map p.subtype) := by
  rw [← spanMap_eq_map, ← spanMap_eq_map (f := p.subtype), ← spanMap_comp, ← spanMap_comp]
  rfl

lemma spanMap_restrict_comap (h : ∀ x ∈ p, f x ∈ p') (hq : q ≤ p) :
    spanMap (f.restrict h) (q.comap p.subtype) = (spanMap f q).comap p'.subtype := by
  apply Submodule.map_injective_of_injective p'.injective_subtype
  rw [spanMap_restrict_map, Submodule.map_comap_subtype, Submodule.map_comap_subtype,
    inf_eq_right.mpr hq, inf_eq_right.mpr (spanMap_le.mpr (fun _ hx ↦ h _ (hq hx)))]

lemma IsBC.spanMap_eq (h : ∀ x ∈ p, f x ∈ p') (hf : IsBC (f.restrict h)) :
    spanMap f p = p' := by
  simpa only [hf.spanMap_top, Submodule.map_subtype_top] using (spanMap_restrict_map h ⊤).symm

lemma IsBC.surjective_lift (hf : IsBC f) {g : M →ₛₗ[σ] N'} (hg : spanMap g ⊤ = ⊤) :
    Function.Surjective (hf.lift g) := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← hg, spanMap_le]
  exact fun x _ ↦ ⟨f x, hf.lift_apply ..⟩

open scoped Pointwise in
lemma spanMap_smul (f : M →ₛₗ[σ] M') (z : R) (p : Submodule R M) :
    spanMap f (z • p) = σ z • spanMap f p := by
  let a : M →ₗ[R] M := z • LinearMap.id
  let b : M' →ₗ[S] M' := σ z • LinearMap.id
  change spanMap f (p.map a) = (spanMap f p).map b
  have : f.comp a = b.comp f := LinearMap.ext (f.map_smulₛₗ _)
  rw [← spanMap_eq_map, ← spanMap_eq_map (f := b), ← spanMap_comp, ← spanMap_comp, this]

end OAI.NumberTheory.Langlands
