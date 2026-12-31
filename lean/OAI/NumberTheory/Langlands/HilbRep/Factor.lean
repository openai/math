module

public import OAI.NumberTheory.Langlands.HilbRep.Basic
import OAI.NumberTheory.Langlands.HilbRep.Intertwines.SchurIso

/-!
# Uniqueness of constituents on a factor

If an irreducible unitary representation restricted to a direct factor has an
irreducible constituent, that constituent is unique up to isomorphism, and
intertwiners to it separate vectors. Indeed, arbitrary group elements almost commute
with this factor, up to an inner automorphism. So we can modify an intertwiner by
translation, and exploit irreducibility on the large group.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbRep

variable {G H : Type*} [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H]

/-- Maps onto a factor, in the weak sense that conjugation by each element of `G` can be
simulated by an inner automorphism of `H`. -/
def IsFactor (i : H →* G) : Prop :=
  ∀ g : G, ∃ k : H, ∀ h : H, g * i h = i (k * h * k⁻¹) * g

/-- Intertwiners to `σ` separate points. -/
def SpannedBy (π σ : HilbRep G) : Prop :=
  ∀ x : π, x ≠ 0 → ∃ L : π →L[ℂ] σ, π.Intertwines σ L ∧ L x ≠ 0

lemma SpannedBy.of_iso {π π' σ : HilbRep G} (h : π.SpannedBy σ) (he : π.IsIso π') :
    π'.SpannedBy σ := by
  obtain ⟨e, he⟩ := he.symm
  intro x hx
  obtain ⟨L, hL, hn⟩ := h (e x) ((map_ne_zero_iff _ e.injective).mpr hx)
  exact ⟨L.comp e.toLinearIsometry.toContinuousLinearMap, hL.comp he, hn⟩

lemma SpannedBy.unique {π σ τ : HilbRep G} (h : π.SpannedBy σ)
    (us : σ.Unitary) (ut : τ.Unitary) (hs : σ.Irred) (ht : τ.Irred)
    {T : τ →L[ℂ] π} (hT : τ.Intertwines π T) (hne : T ≠ 0) :
    τ.IsIso σ := by
  obtain ⟨x, hx⟩ : ∃ x, T x ≠ 0 := by
    by_contra! hh
    exact hne (ContinuousLinearMap.ext hh)
  obtain ⟨L, hL, hn⟩ := h (T x) hx
  have hm : τ.Intertwines σ (L.comp T) := hL.comp hT
  exact hm.isIso_of_ne_zero ut us ht hs (fun he => hn (DFunLike.congr_fun he x))

variable {i : H →* G} {π : HilbRep G} {σ : HilbRep H}

lemma IsFactor.isotypic {hc : Continuous i} (hi : IsFactor i) (hir : π.Irred)
    {T : π →L[ℂ] σ} (hT : (π.comp i hc).Intertwines σ T) (hne : T ≠ 0) :
    (π.comp i hc).SpannedBy σ := by
  intro x hx
  obtain ⟨g, hg⟩ : ∃ g, T (π.ρ g x) ≠ 0 := by
    by_contra! hh
    exact hne (ContinuousLinearMap.ext_on (hir.dense_cyclic hx) (by rintro _ ⟨g, rfl⟩; exact hh g))
  obtain ⟨k, hk⟩ := hi g
  refine ⟨(σ.ρ k⁻¹).comp (T.comp (π.ρ g)), ?_,
    (map_ne_zero_iff _ (σ.ρ_injective k⁻¹)).mpr hg⟩
  intro h y
  change σ.ρ k⁻¹ (T (π.ρ g (π.ρ (i h) y))) = σ.ρ h (σ.ρ k⁻¹ (T (π.ρ g y)))
  have hT' (h) (z) : T (π.ρ (i h) z) = σ.ρ h (T z) := hT h z
  rw [← ρ_mul, hk, ρ_mul, hT', ← ρ_mul, ← ρ_mul,
    mul_assoc k, inv_mul_cancel_left]

lemma Contains.isotypic [Nontrivial σ] (h : π.Contains i σ)
    (hc : Continuous i) (hi : IsFactor i)
    (hir : π.Irred) (hu : π.Unitary) (hs : σ.Unitary) :
    (π.comp i hc).SpannedBy σ := by
  obtain ⟨e, he⟩ := h
  let T : σ →L[ℂ] π := e.toContinuousLinearMap
  have ht : σ.Intertwines (π.comp i hc) T := he
  have hn : T ≠ 0 := by
    obtain ⟨x, hx⟩ := exists_ne (0 : σ)
    intro h0
    exact hx (e.injective (by rw [map_zero]; exact DFunLike.congr_fun h0 x))
  apply hi.isotypic hir (ht.adjoint hs (hu.comp i hc))
  exact (map_ne_zero_iff _ ContinuousLinearMap.adjoint.injective).mpr hn

lemma Contains.of_left_iso {π' : HilbRep G} (h : π.Contains i σ) (he : π.IsIso π') :
    π'.Contains i σ := by
  obtain ⟨T, hT⟩ := h
  obtain ⟨e, he⟩ := he
  refine ⟨e.toLinearIsometry.comp T, fun g x => ?_⟩
  change e (T (σ.ρ g x)) = _
  rw [hT]
  exact he _ _

lemma Contains.of_right_iso {τ : HilbRep H} (h : π.Contains i σ) (he : σ.IsIso τ) :
    π.Contains i τ := by
  obtain ⟨T, hT⟩ := h
  obtain ⟨e, he⟩ := he.symm
  refine ⟨T.comp e.toLinearIsometry, fun g x => ?_⟩
  change T (e (τ.ρ g x)) = _
  rw [he]
  exact hT _ _

lemma Contains.unique {τ : HilbRep H} (h : π.Contains i σ) (h' : π.Contains i τ)
    (hc : Continuous i) (hi : IsFactor i)
    (hir : π.Irred) (hu : π.Unitary)
    (us : σ.Unitary) (ut : τ.Unitary) (hs : σ.Irred) (ht : τ.Irred) :
    σ.IsIso τ := by
  have := hs.nontrivial
  have := ht.nontrivial
  obtain ⟨e, he⟩ := h
  apply (h'.isotypic hc hi hir hu ut).unique ut us ht hs
    (T := e.toContinuousLinearMap) he
  obtain ⟨x, hx⟩ := exists_ne (0 : σ)
  intro h0
  exact hx (e.injective (by rw [map_zero]; exact DFunLike.congr_fun h0 x))

end OAI.NumberTheory.Langlands.HilbRep
