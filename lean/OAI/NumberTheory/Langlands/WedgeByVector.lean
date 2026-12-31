module

public import OAI.NumberTheory.Langlands.FRep.ExteriorDefs

/-!
# Wedge product by vectors
-/

@[expose] public section

noncomputable section

open TensorProduct

namespace OAI.NumberTheory.Langlands.exteriorPower
open _root_.exteriorPower

variable (R : Type*) [CommRing R]
  {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (n : ℕ)

/-- Wedge product on the left by a vector. -/
def wedge : M →ₗ[R] ⋀[R]^n M →ₗ[R] ⋀[R]^(n + 1) M :=
  alternatingMapLinearEquiv.toLinearMap ∘ₗ (ιMulti R (n + 1)).curryLeft

lemma wedge_ιMulti (x : M) (v : Fin n → M) :
    wedge R n x (ιMulti R n v) = ιMulti R (n + 1) (Fin.cons x v) := by
  rw [wedge, LinearMap.comp_apply, LinearEquiv.coe_coe, alternatingMapLinearEquiv_apply_ιMulti]
  rfl

lemma map_comp_wedge (f : M →ₗ[R] N) (x : M) :
    (exteriorPower.map (n + 1) f).comp (wedge R n x) =
      (wedge R n (f x)).comp (exteriorPower.map n f) := by
  apply linearMap_ext
  ext v : 1
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
    wedge_ιMulti, map_apply_ιMulti]
  congr 1
  funext i
  cases i using Fin.cases <;> simp

lemma wedge_lift_surjective :
    Function.Surjective (TensorProduct.lift (wedge R (M := M) n)) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← ιMulti_span, Submodule.span_le]
  rintro _ ⟨v, rfl⟩
  exact ⟨v 0 ⊗ₜ[R] ιMulti R n (Fin.tail v), by rw [lift.tmul, wedge_ιMulti, Fin.cons_self_tail]⟩

end OAI.NumberTheory.Langlands.exteriorPower

namespace OAI.NumberTheory.Langlands.FRep

variable {k : Type} [Field k] {G : Type*} [Group G]
  (X : FRep k G) (n : ℕ)

/-- Wedge product as an intertwining map. -/
def wedge : (X.tensor (X.exterior n)).Hom (X.exterior (n + 1)) where
  toLinearMap := TensorProduct.lift (exteriorPower.wedge k n)
  isIntertwining' g := by
    let f := X.ρ g
    let w := exteriorPower.wedge k (M := X) n
    change (TensorProduct.lift w).comp (TensorProduct.map f (exteriorPower.map n f)) =
      (exteriorPower.map (n + 1) f).comp (TensorProduct.lift w)
    apply TensorProduct.ext
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    rw [LinearMap.compr₂ₛₗ_apply, LinearMap.compr₂ₛₗ_apply, mk_apply,
      LinearMap.comp_apply, LinearMap.comp_apply, map_tmul, lift.tmul, lift.tmul]
    exact (LinearMap.congr_fun (exteriorPower.map_comp_wedge k n f x) y).symm

lemma wedge_surjective : Function.Surjective (X.wedge n) :=
  exteriorPower.wedge_lift_surjective k n

end OAI.NumberTheory.Langlands.FRep
