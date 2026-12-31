module

public import OAI.NumberTheory.Langlands.HilbRepCore

/-!
# Basic lemmas on Hilbert representations

Unitarity, irreducibility, intertwining maps and isomorphisms.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace OAI.NumberTheory.Langlands.HilbRep

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {π σ τ : HilbRep G}

section

variable (π)

lemma ρ_one (x : π) : π.ρ 1 x = x := by rw [map_one]; rfl

lemma ρ_mul (g h : G) (x : π) : π.ρ (g * h) x = π.ρ g (π.ρ h x) := by rw [map_mul]; rfl

lemma ρ_inv_ρ (g : G) (x : π) : π.ρ g⁻¹ (π.ρ g x) = x := by
  rw [← ρ_mul, inv_mul_cancel, ρ_one]

lemma ρ_ρ_inv (g : G) (x : π) : π.ρ g (π.ρ g⁻¹ x) = x := by
  rw [← ρ_mul, mul_inv_cancel, ρ_one]

lemma ρ_injective (g : G) : Function.Injective (π.ρ g) :=
  Function.LeftInverse.injective (π.ρ_inv_ρ g)

lemma ρ_surjective (g : G) : Function.Surjective (π.ρ g) :=
  fun x => ⟨_, π.ρ_ρ_inv g x⟩

lemma comp_ρ (i : H →* G) (hi : Continuous i) (g : H) :
    (π.comp i hi).ρ g = π.ρ (i g) := rfl

lemma res_ρ (K : Subgroup G) (g : K) : (π.res K).ρ g = π.ρ g := rfl

end

namespace Unitary

/-- Action bundled as a homomorphism to the unitary group. -/
def iso (h : π.Unitary) : G →* π ≃ₗᵢ[ℂ] π where
  toFun g := {
    (π.ρ g).toLinearMap with
    invFun := π.ρ g⁻¹
    left_inv := π.ρ_inv_ρ g
    right_inv := π.ρ_ρ_inv g
    norm_map' := h g }
  map_one' := LinearIsometryEquiv.ext π.ρ_one
  map_mul' g g' := LinearIsometryEquiv.ext (π.ρ_mul g g')

lemma iso_apply (h : π.Unitary) (g : G) (x : π) : h.iso g x = π.ρ g x := rfl

lemma inner (h : π.Unitary) (g : G) (x y : π) :
    ⟪π.ρ g x, π.ρ g y⟫_ℂ = ⟪x, y⟫_ℂ :=
  (h.iso g).inner_map_map x y

lemma inner_left (h : π.Unitary) (g : G) (x y : π) :
    ⟪π.ρ g x, y⟫_ℂ = ⟪x, π.ρ g⁻¹ y⟫_ℂ := by
  rw [← h.inner g x, π.ρ_ρ_inv]

lemma inner_right (h : π.Unitary) (g : G) (x y : π) :
    ⟪x, π.ρ g y⟫_ℂ = ⟪π.ρ g⁻¹ x, y⟫_ℂ := by
  rw [h.inner_left, inv_inv]

lemma opNorm_le (h : π.Unitary) (g : G) : ‖π.ρ g‖ ≤ 1 :=
  (π.ρ g).opNorm_le_bound zero_le_one (fun x => by rw [h g x, one_mul])

lemma comp (h : π.Unitary) (i : H →* G) (hi : Continuous i) : (π.comp i hi).Unitary :=
  fun g => h (i g)

lemma res (h : π.Unitary) (K : Subgroup G) : (π.res K).Unitary := fun g => h g

end Unitary

lemma Stable.closure {S : Submodule ℂ π} (h : π.Stable S) :
    π.Stable S.topologicalClosure := by
  intro g x hx
  have hm : Set.MapsTo (π.ρ g) (S : Set π) (S : Set π) := fun _ => h g
  exact hm.closure (π.ρ g).continuous hx

section

variable (π)

/-- Linear span of the orbit. -/
def cyclic (x : π) : Submodule ℂ π :=
  Submodule.span ℂ (Set.range (fun g => π.ρ g x))

lemma ρ_mem_cyclic (g : G) (x : π) : π.ρ g x ∈ π.cyclic x :=
  Submodule.subset_span ⟨g, rfl⟩

lemma mem_cyclic (x : π) : x ∈ π.cyclic x := by
  simpa only [π.ρ_one] using π.ρ_mem_cyclic 1 x

lemma stable_cyclic (x : π) : π.Stable (π.cyclic x) := by
  intro g
  change π.cyclic x ≤ (π.cyclic x).comap (π.ρ g).toLinearMap
  rw [cyclic, Submodule.span_le]
  rintro _ ⟨g', rfl⟩
  change π.ρ g (π.ρ g' x) ∈ π.cyclic x
  rw [← π.ρ_mul]
  exact π.ρ_mem_cyclic _ _

end

namespace Irred

lemma nontrivial (h : π.Irred) : Nontrivial π := h.1

lemma dense (h : π.Irred) {S : Submodule ℂ π} (hs : π.Stable S) (hne : S ≠ ⊥) :
    Dense (S : Set π) := by
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  rcases h.2 _ S.isClosed_topologicalClosure hs.closure with hb | ht
  · exact (hne (le_bot_iff.mp (S.le_topologicalClosure.trans hb.le))).elim
  · exact ht

lemma dense_cyclic (h : π.Irred) {x : π} (hx : x ≠ 0) : Dense (π.cyclic x : Set π) :=
  h.dense (π.stable_cyclic x) fun hb => hx (Submodule.mem_bot _ |>.mp (hb.le (π.mem_cyclic x)))

end Irred

namespace Intertwines

lemma comp {f : π → σ} {g : σ → τ} (hg : σ.Intertwines τ g) (hf : π.Intertwines σ f) :
    π.Intertwines τ (g ∘ f) := by intro h x; rw [Function.comp_apply, hf, hg]; rfl

lemma symm {e : π ≃ₗᵢ[ℂ] σ} (he : π.Intertwines σ e) :
    σ.Intertwines π e.symm := by
  intro g y
  apply e.injective
  rw [he, e.apply_symm_apply, e.apply_symm_apply]

lemma isIso {e : π ≃ₗᵢ[ℂ] σ} (he : π.Intertwines σ e) : π.IsIso σ := ⟨e, he⟩

variable {L : π →L[ℂ] σ}

lemma stable_range (h : π.Intertwines σ L) :
    σ.Stable L.toLinearMap.range := by
  rintro g _ ⟨x, rfl⟩
  exact ⟨_, h g x⟩

lemma stable_ker (h : π.Intertwines σ L) :
    π.Stable L.toLinearMap.ker := by
  intro g x (hx : L x = 0)
  change L (π.ρ g x) = 0
  rw [h, hx, map_zero]

lemma denseRange (h : π.Intertwines σ L) (hi : σ.Irred) (hne : L ≠ 0) :
    DenseRange L := by
  apply hi.dense h.stable_range
  intro hb
  apply hne
  apply ContinuousLinearMap.ext
  intro x
  exact Submodule.mem_bot _ |>.mp (hb.le ⟨x, rfl⟩)

lemma injective (h : π.Intertwines σ L) (hi : π.Irred) (hne : L ≠ 0) :
    Function.Injective L := by
  rcases hi.2 _ L.isClosed_ker h.stable_ker with hb | ht
  · exact LinearMap.ker_eq_bot.mp hb
  · exact (hne (ContinuousLinearMap.ext fun x => ht.ge (Submodule.mem_top (x := x)))).elim

end Intertwines

namespace IsIso

@[refl] lemma refl (π : HilbRep G) : π.IsIso π := ⟨.refl ℂ π, fun _ _ => rfl⟩

lemma symm (h : π.IsIso σ) : σ.IsIso π := by
  obtain ⟨e, he⟩ := h
  exact he.symm.isIso

lemma trans (h : π.IsIso σ) (h' : σ.IsIso τ) : π.IsIso τ := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  exact ⟨e.trans e', he'.comp he⟩

lemma comp (h : π.IsIso σ) (i : H →* G) (hi : Continuous i) :
    (π.comp i hi).IsIso (σ.comp i hi) := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun g => he (i g)⟩

lemma unitary (h : π.IsIso σ) (hu : π.Unitary) : σ.Unitary := by
  obtain ⟨e, he⟩ := h
  intro g y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [← he, e.norm_map, e.norm_map, hu g x]

lemma irred (h : π.IsIso σ) (hi : π.Irred) : σ.Irred := by
  obtain ⟨e, he⟩ := h
  have := hi.nontrivial
  refine ⟨e.injective.nontrivial, fun S hc hs => ?_⟩
  let T := S.comap e.toLinearEquiv.toLinearMap
  have ht : π.Stable T := by
    intro g x hx
    change e (π.ρ g x) ∈ S
    rw [he]
    exact hs g hx
  rcases hi.2 T (hc.preimage e.continuous) ht with hb | ht
  · left
    refine le_bot_iff.mp fun y hy => ?_
    obtain ⟨x, rfl⟩ := e.surjective y
    have hx : x = 0 := hb.le hy
    rw [hx, map_zero]
    exact Submodule.zero_mem _
  · right
    refine Submodule.eq_top_iff'.mpr fun y => ?_
    obtain ⟨x, rfl⟩ := e.surjective y
    exact show x ∈ T from ht.ge Submodule.mem_top

lemma diagonal (h : π.IsIso σ) : π.diagonal = σ.diagonal := by
  obtain ⟨e, he⟩ := h
  rw [HilbRep.diagonal, HilbRep.diagonal, ← e.surjective.range_comp]
  refine congrArg Set.range (funext fun x => funext fun g => ?_)
  change _ = ⟪e x, σ.ρ g (e x)⟫_ℂ
  rw [← he, e.inner_map_map]

end IsIso

end OAI.NumberTheory.Langlands.HilbRep
