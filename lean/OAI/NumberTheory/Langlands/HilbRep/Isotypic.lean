module

public import OAI.NumberTheory.Langlands.CompactURep
public import OAI.NumberTheory.Langlands.HilbRep.Representation

/-!
# Isotypic subspace in a Hilbert representation

For a given finite-dimensional unitary representation `X` (typically irreducible),
we take the **algebraic** sum of all images of `X`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbRep

open Representation

variable {G : Type*} [Group G] [TopologicalSpace G]
  (H : HilbRep G) (X : URep G)

/-- Intertwiners from a unitary representation. -/
abbrev From := IntertwiningMap X.act H.rep

/-- The isotypic subspace, algebraically. -/
def Isotypic : Submodule ℂ H :=
  ⨆ f : H.From X, LinearMap.range f.toLinearMap

theorem isotypic_le_iff {S : Submodule ℂ H} :
    H.Isotypic X ≤ S ↔ ∀ (f : H.From X) (x), f x ∈ S := by
  rw [Isotypic, iSup_le_iff]
  exact ⟨fun h f x => h f ⟨x, rfl⟩, fun h f _ ⟨x, hx⟩ => hx ▸ h f x⟩

theorem mem_isotypic (f : H.From X) (x) : f x ∈ H.Isotypic X :=
  (H.isotypic_le_iff X).mp le_rfl f x

theorem stable_isotypic : H.Stable (H.Isotypic X) := by
  intro g
  change H.Isotypic X ≤ (H.Isotypic X).comap (H.rep g)
  rw [isotypic_le_iff]
  intro f x
  rw [Submodule.mem_comap, ← f.isIntertwining]
  exact H.mem_isotypic X _ _

variable {H X}

def From.mk (f : X.Space →ₗ[ℂ] H)
    (h : ∀ g x, f (X.act g x) = H.ρ g (f x)) : H.From X :=
  ⟨f, fun g => LinearMap.ext (h g)⟩

theorem From.apply_act (f : H.From X) (g) (x) : f (X.act g x) = H.ρ g (f x) :=
  f.isIntertwining _ _ g x

theorem map_isotypic {V : HilbRep G} (f : H →ₗ[ℂ] V) (hf : H.Intertwines V f) :
    (H.Isotypic X).map f ≤ V.Isotypic X := by
  rw [Submodule.map_le_iff_le_comap, isotypic_le_iff]
  intro u x
  let v := From.mk (f.comp u.toLinearMap) fun g y => (congrArg f (u.apply_act g y)).trans (hf ..)
  exact V.mem_isotypic X v x

variable (H)

set_option backward.isDefEq.respectTransparency.types false in
theorem isotypic_le_of_iso {Y : URep G} (e : X.rep.Iso Y.rep) :
    H.Isotypic X ≤ H.Isotypic Y := by
  obtain ⟨e⟩ := e
  rw [isotypic_le_iff]
  intro u x
  let v : H.From Y := u.comp e.symm.toIntertwiningMap
  have hh := H.mem_isotypic Y v (e x)
  change u (e.symm (e x)) ∈ H.Isotypic Y at hh
  rwa [Representation.Equiv.symm_apply_apply] at hh

theorem isotypic_iso {Y : URep G} (e : X.rep.Iso Y.rep) :
    H.Isotypic X = H.Isotypic Y :=
  le_antisymm (H.isotypic_le_of_iso e) (H.isotypic_le_of_iso e.symm)

end OAI.NumberTheory.Langlands.HilbRep
