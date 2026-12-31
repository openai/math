module

public import OAI.NumberTheory.Langlands.HilbRep.Basic
public import OAI.NumberTheory.Langlands.HilbRep.PI.Alternation
import OAI.NumberTheory.Langlands.HilbRep.Separate

/-! # Detecting linear dependence from the alternating identity -/

noncomputable section
namespace OAI.NumberTheory.Langlands.HilbRep.PI

open Equiv Finset

variable {G : Type*} [Group G] [TopologicalSpace G] {π : HilbRep G} {d : ℕ}
  (hi : π.Irred) (hu : π.Unitary)
include hi hu

theorem separate_words {I J : Type} [Fintype I]
    {X : I → π →L[ℂ] π} (hx : LinearIndependent ℂ X)
    {s : Finset J} (w : J → Fin d → I)
    (v : J → π) (k) (hk : k ∈ s)
    (hun : ∀ j ∈ s, w j = w k → j = k)
    (he : ∀ g : Fin d → G, ∑ j ∈ s, weave (X ∘ w j) (π.ρ ∘ g) (v j) = 0) :
    v k = 0 := by
  classical
  induction d generalizing s with
  | zero =>
    have : s = {k} := eq_singleton_iff_unique_mem.mpr
      ⟨hk, fun j hj => hun j hj (funext fun i => Fin.elim0 i)⟩
    simpa [this, weave_zero] using he 1
  | succ d ih =>
    let tail := fun j => w j ∘ Fin.succ
    refine ih (s := s.filter (fun j => w j 0 = w k 0)) tail
      (mem_filter.mpr ⟨hk,rfl⟩) ?_ ?_
    · intro j hj ht
      obtain ⟨hj,h0⟩ := mem_filter.mp hj
      exact hun j hj (funext (Fin.cases h0 (fun _ => congrFun ht _)))
    · intro g
      refine separate hi hu hx
        (fun i => ∑ j ∈ s with w j 0 = i, weave (X ∘ tail j) (π.ρ ∘ g) (v j)) ?_ (w k 0)
      intro a
      rw [← he (Fin.cons a g), ← sum_fiberwise s (fun j => w j 0)]
      refine sum_congr rfl (fun i _ => ?_)
      rw [map_sum, map_sum]
      refine sum_congr rfl (fun j hj => ?_)
      obtain ⟨_,rfl⟩ := mem_filter.mp hj
      simp [weave_succ, Function.comp_def, tail]

public theorem dependent (X : Fin d → π →L[ℂ] π)
    (he : ∀ g : Fin d → G, capelli X (π.ρ ∘ g) = 0) :
    ¬ LinearIndependent ℂ X := by
  intro hx
  have := hi.nontrivial
  obtain ⟨x,hx0⟩ := exists_ne (0 : π)
  have h := separate_words hi hu hx (fun σ : Perm (Fin d) => ⇑σ)
    (fun σ => sign σ • x) 1 (mem_univ _)
    (fun _ _ e => DFunLike.coe_injective e)
    (fun g => by simpa [capelli, _root_.sum_apply] using DFunLike.congr_fun (he g) x)
  exact hx0 (by simpa [sign] using h)

end OAI.NumberTheory.Langlands.HilbRep.PI
