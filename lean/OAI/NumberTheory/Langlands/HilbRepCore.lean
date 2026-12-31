module

public import Mathlib.RingTheory.Finiteness.Defs
public import OAI.NumberTheory.Langlands.HilbRepDefs

/-!
# Restriction, fixed vectors and other core definitions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

namespace HilbRep

variable (π : HilbRep G)

/-- Restrict a Hilbert representation along a continuous homomorphism. -/
abbrev comp (i : H →* G) (hi : Continuous i) : HilbRep H where
  V := π.V
  ρ := π.ρ.comp i
  continuous_ρ x := (π.continuous_ρ x).comp hi

/-- Restrict to a subgroup. -/
abbrev res (K : Subgroup G) : HilbRep K :=
  π.comp K.subtype continuous_subtype_val

/-- Vectors fixed under a subgroup. -/
def fixed (K : Subgroup G) : Submodule ℂ π where
  carrier := {x | ∀ k ∈ K, π.ρ k x = x}
  zero_mem' _ _ := map_zero _
  add_mem' {x y} hx hy k hk := by rw [map_add, hx k hk, hy k hk]
  smul_mem' t {x} hx k hk := by rw [map_smul, hx k hk]

theorem mem_fixed {K : Subgroup G} {x : π} :
    x ∈ π.fixed K ↔ ∀ k ∈ K, π.ρ k x = x := Iff.rfl

/-- The orbit under `K` spans a finite-dimensional space. -/
def KFinite (K : Subgroup G) (x : π) : Prop :=
  (Submodule.span ℂ (Set.range (fun k : K => π.ρ k x))).FG

variable (G) in
/-- Trivial one-dimensional representation. -/
abbrev trivial : HilbRep G where
  V := ℂ
  ρ := 1
  continuous_ρ _ := continuous_const

theorem trivial_unitary : (trivial G).Unitary := fun _ _ => rfl

theorem trivial_irred : (trivial G).Irred := by
  refine ⟨inferInstanceAs (Nontrivial ℂ), fun (S : Submodule ℂ ℂ) _ _ => ?_⟩
  refine or_iff_not_imp_left.mpr fun h => ?_
  obtain ⟨x, hx, hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  refine Submodule.eq_top_iff'.mpr fun y => ?_
  simpa only [smul_eq_mul, div_mul_cancel₀ y hx'] using S.smul_mem (y / x) hx

/-- An isometric copy occurs on restriction. -/
def Contains (i : H →* G) (σ : HilbRep H) : Prop :=
  ∃ L : σ →ₗᵢ[ℂ] π, ∀ h x, L (σ.ρ h x) = π.ρ (i h) (L x)

end HilbRep

namespace HilbDual

/-- Class of the trivial representation. -/
def trivial : HilbDual G :=
  (HilbRep.trivial G).mkDual HilbRep.trivial_unitary HilbRep.trivial_irred

instance : Inhabited (HilbDual G) := ⟨trivial⟩

/-- Choose a constituent of the restriction, when one exists. Used when admissibility
or factorization results establish this unconditionally. -/
def pullFactor (π : HilbDual G) (i : H →* G) : HilbDual H :=
  Classical.epsilon fun σ => π.rep.Contains i σ.rep

end HilbDual

end OAI.NumberTheory.Langlands
