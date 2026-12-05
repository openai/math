module

public import OAI.Yamabe.Manifolds.Gram.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

namespace OAI

/-!
Algebraic duality for the elliptic bootstrap.
-/

public section

namespace Yamabe.Elliptic.Fredholm

open Function Module

variable {K Z Y : Type*} [Field K]
  [AddCommGroup Z] [Module K Z] [AddCommGroup Y] [Module K Y]

/-- A linear map, symmetric for a pairing, Fredholm of index zero. -/
structure Alternative (L : Z →ₗ[K] Y) (pair : Z →ₗ[K] Dual K Y) : Prop where
  ker_finiteDimensional : FiniteDimensional K (LinearMap.ker L)
  coker_finiteDimensional : FiniteDimensional K (Y ⧸ LinearMap.range L)
  dim : finrank K (LinearMap.ker L) = finrank K (Y ⧸ LinearMap.range L)
  injective : Injective pair
  symmetry (v w : Z) : pair v (L w) = pair w (L v)

namespace Alternative

variable {L : Z →ₗ[K] Y} {pair : Z →ₗ[K] Dual K Y}
  (h : Alternative L pair)

include h

/-- The annihilator of the range consists of pairings with elements of the kernel. -/
lemma annihilator {u : Dual K Y}
    (hu : u ∈ (LinearMap.range L).dualAnnihilator) :
    ∃ v : Z, L v = 0 ∧ pair v = u := by
  have := h.ker_finiteDimensional
  have := h.coker_finiteDimensional
  let e := (LinearMap.range L).dualQuotEquivDualAnnihilator
  have := Module.Finite.equiv e
  have hdim : finrank K (LinearMap.ker L) =
      finrank K (LinearMap.range L).dualAnnihilator := by
    rw [h.dim, ← e.finrank_eq, Subspace.dual_finrank_eq]
  let p : LinearMap.ker L →ₗ[K] (LinearMap.range L).dualAnnihilator :=
    pair.restrict (by
      intro v hv
      change L v = 0 at hv
      rw [Submodule.mem_dualAnnihilator]
      rintro _ ⟨w, rfl⟩
      rw [h.symmetry, hv, map_zero])
  have hi : Injective p := by
    intro a b hab
    apply Subtype.ext
    apply h.injective
    exact congrArg Subtype.val hab
  have his := LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (K := K) (V := LinearMap.ker L) (V₂ := (LinearMap.range L).dualAnnihilator) (f := p) hdim
  have hs := his.mp hi
  obtain ⟨v, hv⟩ := hs ⟨u, hu⟩
  exact ⟨v, v.property, congrArg Subtype.val hv⟩

lemma mem_range {f : Y} :
    f ∈ LinearMap.range L ↔ ∀ v, L v = 0 → pair v f = 0 := by
  constructor
  · rintro ⟨w, rfl⟩ v hv
    rw [h.symmetry, hv, map_zero]
  · intro hf
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp ?_
    intro u hu
    obtain ⟨v, hv, rfl⟩ := h.annihilator hu
    exact hf v hv

/-- A weak solution in Y* is represented by a solution in Z. -/
lemma represent {u : Dual K Y} {f : Y}
    (hu : ∀ v, u (L v) = pair v f) :
    ∃ z : Z, L z = f ∧ pair z = u := by
  have hf : f ∈ LinearMap.range L := by
    rw [h.mem_range]
    intro v hv
    rw [← hu, hv, map_zero]
  obtain ⟨w, rfl⟩ := hf
  have ann : u - pair w ∈ (LinearMap.range L).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.sub_apply, hu, h.symmetry, sub_self]
  obtain ⟨v, hv, eq⟩ := h.annihilator ann
  refine ⟨v + w, ?_, ?_⟩
  · rw [map_add, hv, zero_add]
  · rw [map_add, eq, sub_add_cancel]

end Alternative

open Yamabe.Manifolds

/-- If an endomorphism has trivial kernel then so does its metric transpose. -/
lemma transpose_ker {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {g : Gram V} (hg : IsGram g)
    (A B : V → V) (he : ∀ x y, g (A x) y = g x (B y))
    (ha : ∀ x, A x = 0 → x = 0) (y : V) (hy : B y = 0) : y = 0 := by
  let L : V →ₗ[ℝ] V :=
    { toFun := A
      map_add' := fun x z => hg.ext_left fun v => by simp [he]
      map_smul' := fun t x => hg.ext_left fun v => by simp [he] }
  have hj : Injective L := (injective_iff_map_eq_zero L).mpr ha
  obtain ⟨x, hx⟩ : ∃ x, A x = y := LinearMap.surjective_of_injective hj y
  apply hg.self_eq_zero.mp
  calc
    g y y = g (A x) y := by rw [hx]
    _ = 0 := by rw [he, hy, map_zero]

end Yamabe.Elliptic.Fredholm

end

end OAI
