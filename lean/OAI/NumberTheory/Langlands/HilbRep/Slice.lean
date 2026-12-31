module

public import OAI.NumberTheory.Langlands.HilbRep.Factor
import OAI.NumberTheory.Langlands.HilbRep.Subrep
import OAI.NumberTheory.Langlands.HilbRep.Schur

/-!
# Slices for isotypic representations

If π is a multiple of σ, one expects a tensor factorization
π = σ ⊗ multiplicity. Rather than choose that structure, we study the
slice of π over a line in σ, using the separating family of intertwiners.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.HilbRep

open scoped InnerProductSpace

variable {G : Type*} [Group G] [TopologicalSpace G]

def slice (π : HilbRep G) (σ : HilbDual G) (w : σ.rep) : Submodule ℂ π :=
  ⨅ (L : π →L[ℂ] σ.rep) (_ : π.Intertwines σ.rep L),
    (ℂ ∙ w).comap L.toLinearMap

namespace Slice

variable {π : HilbRep G} {σ : HilbDual G} {w : σ.rep} {x y : π}

theorem mem :
    x ∈ π.slice σ w ↔
      ∀ L : π →L[ℂ] σ.rep, π.Intertwines σ.rep L → ∃ c : ℂ, c • w = L x := by
  simp only [slice,Submodule.mem_iInf,Submodule.mem_comap,Submodule.mem_span_singleton]
  rfl

theorem closed : IsClosed (π.slice σ w : Set π) := by
  simp only [slice,Submodule.coe_iInf]
  exact isClosed_iInter fun L => isClosed_iInter fun _ =>
    (ℂ ∙ w).closed_of_finiteDimensional.preimage L.continuous

theorem stable {A : π →L[ℂ] π} (hA : π.Intertwines π A) (hx : x ∈ π.slice σ w) :
    A x ∈ π.slice σ w :=
  mem.mpr fun L hL => mem.mp hx (L.comp A) (hL.comp hA)

theorem of_map {A : σ.rep →L[ℂ] π} (hA : σ.rep.Intertwines π A) :
    A w ∈ π.slice σ w := by
  refine mem.mpr fun L hL => ?_
  obtain ⟨c,hc⟩ := Intertwines.exists_scalar (T := L.comp A)
    (hL.comp hA) σ.unitary σ.irred
  exact ⟨c, DFunLike.congr_fun hc.symm w⟩

variable (hu : π.Unitary) (hs : π.SpannedBy σ.rep)
include hu hs

theorem test (hx : x ∈ π.slice σ w)
    (h : ∀ L : π →L[ℂ] σ.rep, π.Intertwines σ.rep L → ⟪w,L y⟫_ℂ = 0) :
    ⟪x,y⟫_ℂ = 0 := by
  have : CompleteSpace (π.slice σ w) := closed.completeSpace_coe
  let p := (π.slice σ w).orthogonalProjectionOnto y
  have hp (u : π) (hu : u ∈ π.slice σ w) : ⟪u,p.val⟫_ℂ = ⟪u,y⟫_ℂ :=
    (π.slice σ w).inner_orthogonalProjectionOnto_eq_of_mem_left ⟨u,hu⟩ y
  suffices he : p.val = 0 by rw [← hp x hx,he,inner_zero_right]
  by_contra hn
  obtain ⟨L,hL,hn⟩ := hs _ hn
  obtain ⟨c,hc⟩ := mem.mp p.property L hL
  have : ⟪c • w,L p.val⟫_ℂ = 0 := by
    rw [inner_smul_left, ← L.adjoint_inner_left,
      hp _ (of_map (hL.adjoint hu σ.unitary)),L.adjoint_inner_left,h L hL,mul_zero]
  rw [hc,inner_self_eq_zero] at this
  exact hn this

theorem coeff (hw : ‖w‖ = 1)
    (hx : x ∈ π.slice σ w) (hy : y ∈ π.slice σ w) (g : G) :
    ⟪x,π.ρ g y⟫_ℂ = ⟪w,σ.rep.ρ g w⟫_ℂ * ⟪x,y⟫_ℂ := by
  rw [← sub_eq_zero, ← inner_smul_right, ← inner_sub_right]
  refine test hu hs hx fun L hL => ?_
  obtain ⟨c,hc⟩ := mem.mp hy L hL
  rw [map_sub,map_smul,hL,← hc,map_smul,inner_sub_right,
    inner_smul_right,inner_smul_right,inner_smul_right,inner_self_eq_norm_sq_to_K,
    hw]
  simp [mul_comm]

theorem impose (hw : w ≠ 0)
    (V : Submodule ℂ π) (hc : IsClosed (V : Set π)) (hv : π.Stable V)
    (hn : V ≠ ⊥) : V ⊓ π.slice σ w ≠ ⊥ := by
  let B : Subrep π := ⟨V,hc,hv⟩
  have := B.nontrivial_iff.mpr hn
  obtain ⟨x,hx⟩ := exists_ne (0 : B.rep)
  obtain ⟨L,hL,hx⟩ := hs (B.emb x) ((map_ne_zero_iff _ B.emb.injective).mpr hx)
  let T := L.comp B.emb.toContinuousLinearMap
  have hT : B.rep.Intertwines σ.rep T := hL.comp B.intertwines_emb
  have ht := hT.adjoint (B.unitary hu) σ.unitary
  have hi : Function.Injective T.adjoint := ht.injective σ.irred
    ((map_ne_zero_iff _ ContinuousLinearMap.adjoint.injective).mpr
      (fun he => hx (DFunLike.congr_fun he _)))
  let A := B.emb.toContinuousLinearMap.comp T.adjoint
  have hA : σ.rep.Intertwines π A := B.intertwines_emb.comp ht
  have hn : A w ≠ 0 := (map_ne_zero_iff A (B.emb.injective.comp hi)).mpr hw
  exact fun he => hn (he.le ⟨B.emb_mem _,of_map hA⟩)

end Slice
end OAI.NumberTheory.Langlands.HilbRep
