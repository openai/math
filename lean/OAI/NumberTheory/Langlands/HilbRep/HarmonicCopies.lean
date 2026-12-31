module

public import OAI.NumberTheory.Langlands.HilbRep.IsotypicOrtho
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import OAI.NumberTheory.Langlands.URep.URepBasic

/-!
# Finite-dimensional isotypic subspaces

They decompose as orthogonal sums of copies. The index dimension is
the algebraic multiplicity (dimension of intertwiner space).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbRep

open scoped InnerProductSpace
open Module

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- A finite decomposition into copies at one isotype. -/
structure Copies (H : HilbRep G) (X : URep G) (n : ℕ) where
  emb : Fin n → X.Space →ₗᵢ[ℂ] H
  intertwines (i g x) : emb i (X.act g x) = H.ρ g (emb i x)
  orth : OrthogonalFamily ℂ (fun _ => X.Space) emb
  full : H.Isotypic X ≤ ⨆ i, LinearMap.range (emb i).toLinearMap

variable {H : HilbRep G} {X : URep G} {n : ℕ}

namespace Copies

variable (c : H.Copies X n)

def toFrom (i : Fin n) : H.From X :=
  .mk (c.emb i).toLinearMap (c.intertwines i)

theorem mem (i x) : c.emb i x ∈ H.Isotypic X :=
  H.mem_isotypic X (c.toFrom i) x

def sumMap : (Fin n → X.Space) →ₗ[ℂ] H where
  toFun v := ∑ i, c.emb i (v i)
  map_add' v w := by simp [Finset.sum_add_distrib]
  map_smul' a v := by simp [Finset.smul_sum]

theorem sumMap_injective : Function.Injective c.sumMap := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  funext i
  exact (inner_self_eq_zero (𝕜 := ℂ)).mp ((c.orth.inner_right_fintype v i (v i)).symm.trans
    (show ⟪_, c.sumMap v⟫_ℂ = 0 from by rw [hv, inner_zero_right]))

theorem range_sumMap : LinearMap.range c.sumMap = H.Isotypic X := by
  apply le_antisymm _ (c.full.trans _)
  · rintro _ ⟨v,rfl⟩
    exact Submodule.sum_mem _ (t := Finset.univ) (fun i _ => c.mem i (v i))
  · rw [iSup_le_iff]
    rintro i _ ⟨x,rfl⟩
    refine ⟨Pi.single i x, ?_⟩
    change ∑ j, c.emb j ((Pi.single i x : Fin n → X.Space) j) = c.emb i x
    rw [Fintype.sum_eq_single i, Pi.single_eq_same]
    intro j hj
    rw [Pi.single_eq_of_ne hj, map_zero]

include c in
theorem finiteDimensional : FiniteDimensional ℂ (H.Isotypic X) := by
  rw [← c.range_sumMap]
  infer_instance

include c in
theorem finrank_eq : finrank ℂ (H.Isotypic X) = n * X.dim := by
  rw [← c.range_sumMap, LinearMap.finrank_range_of_inj c.sumMap_injective, finrank_pi_fintype]
  simp [URep.Space]

end Copies

theorem finiteDimensional_from [FiniteDimensional ℂ (H.Isotypic X)] :
    FiniteDimensional ℂ (H.From X) := by
  let f : H.From X →ₗ[ℂ] (X.Space →ₗ[ℂ] H.Isotypic X) :=
    { toFun := fun u => u.toLinearMap.codRestrict _ (H.mem_isotypic X u)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  exact Module.Finite.of_injective f (fun u v h => DFunLike.ext _ _ fun x =>
    congrArg Subtype.val (DFunLike.congr_fun h x))

theorem Unitary.copies_of_basis (h : H.Unitary) (hx : X.rep.Simple)
    (b : Basis (Fin n) ℂ (H.From X))
    {e : X.Space} (he : ‖e‖ = 1) (hb : Orthonormal ℂ (fun i => b i e)) :
    Nonempty (H.Copies X n) := by
  let f (i : Fin n) : X.Space →ₗᵢ[ℂ] H :=
    { (b i).toLinearMap with
      norm_map' := fun x => by
        change ‖b i x‖ = _
        rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), h.inner_from hx _ _ he,
          inner_self_eq_norm_sq_to_K, hb.1 i, RCLike.ofReal_one, one_pow, one_mul,
          ← norm_eq_sqrt_re_inner] }
  refine ⟨f, fun i => (b i).apply_act, ?_, ?_⟩
  · intro i j hij x y
    exact (h.inner_from hx (b i) (b j) he x y).trans (by rw [hb.2 hij, zero_mul])
  rw [isotypic_le_iff]
  intro u x
  change H.evalFrom X x u ∈ _
  rw [← b.sum_repr u, map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  exact Submodule.smul_mem _ _ ((le_iSup (fun j => LinearMap.range (f j).toLinearMap) i)
    ⟨x,rfl⟩)

theorem Unitary.copies [FiniteDimensional ℂ (H.From X)]
    (h : H.Unitary) (hx : X.rep.Simple) :
    Nonempty (H.Copies X (finrank ℂ (H.From X))) := by
  let i : Fin X.dim := ⟨0, hx.dim_pos.trans_le X.dim_rep.le⟩
  let e : X.Space := EuclideanSpace.single i 1
  have he : ‖e‖ = 1 := by simp [e]
  let V := LinearMap.range (H.evalFrom X e)
  let f : H.From X ≃ₗ[ℂ] V := LinearEquiv.ofInjective _ (h.evalFrom_injective hx he)
  rw [f.finrank_eq]
  let b := stdOrthonormalBasis ℂ V
  apply h.copies_of_basis hx (b.toBasis.map f.symm) he
  have hv (i) : ((b.toBasis.map f.symm) i) e = (b i : H) := by
    rw [Basis.map_apply, OrthonormalBasis.coe_toBasis]
    exact congrArg Subtype.val (f.apply_symm_apply (b i))
  simp_rw [hv]
  exact b.orthonormal

theorem Unitary.finrank_isotypic [FiniteDimensional ℂ (H.Isotypic X)]
    (h : H.Unitary) (hx : X.rep.Simple) :
    finrank ℂ (H.Isotypic X) = finrank ℂ (H.From X) * X.dim :=
  haveI : FiniteDimensional ℂ (H.From X) := finiteDimensional_from
  (h.copies hx).some.finrank_eq

theorem Copies.finrank_from (c : H.Copies X n) (h : H.Unitary) (hx : X.rep.Simple) :
    finrank ℂ (H.From X) = n :=
  haveI := c.finiteDimensional
  Nat.eq_of_mul_eq_mul_right (hx.dim_pos.trans_le X.dim_rep.le)
    ((h.finrank_isotypic hx).symm.trans c.finrank_eq)

end OAI.NumberTheory.Langlands.HilbRep
