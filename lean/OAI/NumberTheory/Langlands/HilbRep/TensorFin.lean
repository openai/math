module

public import OAI.NumberTheory.Langlands.HilbRepDefs
public import OAI.NumberTheory.Langlands.TensorProduct.AlgTensor

/-!
# Binary algebraic tensor product with finite-dimensional coefficients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbRep

open _root_.TensorProduct TensorProduct

variable {G : Type*} [Group G] [TopologicalSpace G]
    (π σ : HilbRep G) [FiniteDimensional ℂ σ]

omit [FiniteDimensional ℂ σ] in
lemma continuous_tensor (x : π ⊗[ℂ] σ) :
    Continuous (fun g => mapL (π.ρ g) (σ.ρ g) x) := by
  induction x with
  | add _ _ ha hb => simp only [map_add]; exact ha.add hb
  | tmul x y =>
    simp_rw [mapL_tmul]
    exact ((mkHilb ℂ π σ).continuous.comp (π.continuous_ρ x)).clm_apply (σ.continuous_ρ y)

/-- Algebraic tensor product with second factor finite-dimensional. -/
@[instance_reducible]
def tensorFin : HilbRep G where
  V := π ⊗[ℂ] σ
  ρ := {
    toFun := fun g => mapL (π.ρ g) (σ.ρ g)
    map_one' := by rw [map_one, map_one]; exact mapL_id_id
    map_mul' := by intros; rw [map_mul, map_mul, mapL_mul] }
  continuous_ρ := continuous_tensor π σ

lemma tensorFin_ρ (g : G) :
    (π.tensorFin σ).ρ g = mapL (π.ρ g) (σ.ρ g) := rfl

lemma tensorFin_tmul (g : G) (x : π) (y : σ) :
    (π.tensorFin σ).ρ g (x ⊗ₜ[ℂ] y) = π.ρ g x ⊗ₜ[ℂ] σ.ρ g y :=
  mapL_tmul ..

variable {π σ}

lemma Unitary.tensorFin (hπ : π.Unitary) (hσ : σ.Unitary) : (π.tensorFin σ).Unitary := by
  intro g x
  let f : π →ₗᵢ[ℂ] π := ⟨(π.ρ g).toLinearMap, hπ g⟩
  let f' : σ →ₗᵢ[ℂ] σ := ⟨(σ.ρ g).toLinearMap, hσ g⟩
  rw [tensorFin_ρ, mapL_apply]
  exact norm_map f f' x

end OAI.NumberTheory.Langlands.HilbRep
