module

public import OAI.NumberTheory.Langlands.HilbRep.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# K-finite vectors

Elementary algebraic theory via cyclic submodules. No topological hypotheses.
`π.finitePart` is for whole group, so in particular
`x ∈ (π.res K).finitePart` is definitionally `π.KFinite K x`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbRep

variable {G : Type*} [Group G] [TopologicalSpace G] (π : HilbRep G) {σ : HilbRep G}

lemma cyclic_le {x : π} {S : Submodule ℂ π} :
    π.cyclic x ≤ S ↔ ∀ g, π.ρ g x ∈ S := by
  rw [cyclic, Submodule.span_le, Set.range_subset_iff]; rfl

lemma cyclic_le_of_stable {S : Submodule ℂ π} (hS : π.Stable S)
    {x : π} (hx : x ∈ S) : π.cyclic x ≤ S :=
  π.cyclic_le.mpr fun g => hS g hx

lemma cyclic_le_cyclic {x y : π} (hx : x ∈ π.cyclic y) : π.cyclic x ≤ π.cyclic y :=
  π.cyclic_le_of_stable (π.stable_cyclic y) hx

/-- The algebraic sum of all finite-dimensional subrepresentations. -/
def finitePart : Submodule ℂ π where
  carrier := {x | (π.cyclic x).FG}
  zero_mem' := Submodule.fg_bot.of_le (π.cyclic_le.mpr fun _ => map_zero _)
  add_mem' {x y} (hx : (π.cyclic x).FG) hy :=
    (hx.sup hy).of_le (π.cyclic_le.mpr fun g => by
      rw [map_add]
      exact Submodule.add_mem_sup (π.ρ_mem_cyclic g x) (π.ρ_mem_cyclic g y))
  smul_mem' t {x} (hx : (π.cyclic x).FG) :=
    hx.of_le (π.cyclic_le_cyclic ((π.cyclic x).smul_mem t (π.mem_cyclic x)))

lemma mem_finitePart {x : π} : x ∈ π.finitePart ↔ (π.cyclic x).FG := Iff.rfl

lemma finiteDimensional_cyclic {x : π} (hx : x ∈ π.finitePart) :
    FiniteDimensional ℂ (π.cyclic x) := Module.Finite.iff_fg.mpr hx

lemma stable_finitePart : π.Stable π.finitePart := by
  intro g x hx
  exact (π.mem_finitePart.mp hx).of_le (π.cyclic_le_cyclic (π.ρ_mem_cyclic g x))

lemma cyclic_le_finitePart {x : π} (hx : x ∈ π.finitePart) : π.cyclic x ≤ π.finitePart :=
  π.cyclic_le_of_stable π.stable_finitePart hx

lemma mem_finitePart_of_mem {S : Submodule ℂ π} (hS : S.FG) {x : π}
    (hx : ∀ g, π.ρ g x ∈ S) : x ∈ π.finitePart := hS.of_le (π.cyclic_le.mpr hx)

lemma le_finitePart_of_stable {S : Submodule ℂ π} (hS : S.FG) (h : π.Stable S) :
    S ≤ π.finitePart := fun _ hx => π.mem_finitePart_of_mem hS (fun g => h g hx)

lemma mem_finitePart_of_fixed {x : π} (hx : ∀ g, π.ρ g x = x) : x ∈ π.finitePart := by
  apply π.mem_finitePart_of_mem (S := ℂ ∙ x) (Submodule.fg_span_singleton x)
  intro g
  rw [hx]
  exact Submodule.mem_span_singleton_self x

lemma mem_finitePart_of_finiteDimensional [FiniteDimensional ℂ π] (x : π) :
    x ∈ π.finitePart := Module.Finite.iff_fg.mp inferInstance

lemma finitePart_mono {H : Type*} [Group H] [TopologicalSpace H] (i : H →* G) (hi : Continuous i) :
    π.finitePart ≤ (π.comp i hi).finitePart := by
  intro x hx
  exact (π.comp i hi).mem_finitePart_of_mem (π.mem_finitePart.mp hx)
    (fun h => π.ρ_mem_cyclic (i h) x)

variable {π}

namespace Intertwines

variable {F : Type*} [FunLike F π σ] [LinearMapClass F ℂ π σ] {T : F}

lemma cyclic_map (hT : π.Intertwines σ T) (x : π) :
    (π.cyclic x).map (T : π →ₗ[ℂ] σ) = σ.cyclic (T x) := by
  rw [cyclic, Submodule.map_span, ← Set.range_comp, cyclic]
  congr 2
  ext g
  exact hT g x

lemma mem_finitePart (hT : π.Intertwines σ T) {x : π} (hx : x ∈ π.finitePart) :
    T x ∈ σ.finitePart := by
  rw [σ.mem_finitePart, ← hT.cyclic_map]
  exact (π.mem_finitePart.mp hx).map _

lemma mem_finitePart_iff (hT : π.Intertwines σ T) (hi : Function.Injective T) (x : π) :
    T x ∈ σ.finitePart ↔ x ∈ π.finitePart := by
  rw [σ.mem_finitePart, ← hT.cyclic_map, Submodule.fg_map_iff _ hi, π.mem_finitePart]

lemma res {T : π → σ} (hT : π.Intertwines σ T) (K : Subgroup G) :
    (π.res K).Intertwines (σ.res K) T := fun g => hT g

lemma kFinite (hT : π.Intertwines σ T) {K : Subgroup G} {x : π} (hx : π.KFinite K x) :
    σ.KFinite K (T x) := (hT.res K).mem_finitePart hx

lemma kFinite_iff (hT : π.Intertwines σ T) (hi : Function.Injective T)
    (K : Subgroup G) (x : π) : σ.KFinite K (T x) ↔ π.KFinite K x :=
  (hT.res K).mem_finitePart_iff hi x

end Intertwines

variable {K : Subgroup G}

section

variable (π)

lemma kFinite_iff_mem {x : π} : π.KFinite K x ↔ x ∈ (π.res K).finitePart := Iff.rfl

lemma kFinite_zero (K : Subgroup G) : π.KFinite K 0 :=
  (π.res K).finitePart.zero_mem

lemma kFinite_sum {ι : Type*} (s : Finset ι) {f : ι → π} (hf : ∀ i ∈ s, π.KFinite K (f i)) :
    π.KFinite K (∑ i ∈ s, f i) := (π.res K).finitePart.sum_mem hf

lemma kFinite_of_fixed {x : π} (hx : x ∈ π.fixed K) : π.KFinite K x :=
  (π.res K).mem_finitePart_of_fixed fun g => hx g g.property

lemma kFinite_of_mem_finitePart {x : π} (hx : x ∈ π.finitePart) : π.KFinite K x :=
  π.finitePart_mono K.subtype continuous_subtype_val hx

lemma kFinite_top {x : π} : π.KFinite ⊤ x ↔ x ∈ π.finitePart :=
  ⟨fun hx => π.mem_finitePart_of_mem hx (fun g =>
    (π.res ⊤).ρ_mem_cyclic ⟨g, True.intro⟩ x), π.kFinite_of_mem_finitePart⟩

end

namespace KFinite

variable {x y : π}

lemma mem_finitePart (hx : π.KFinite K x) : x ∈ (π.res K).finitePart := hx

lemma finiteDimensional (hx : π.KFinite K x) :
    FiniteDimensional ℂ ((π.res K).cyclic x) :=
  (π.res K).finiteDimensional_cyclic hx

lemma add (hx : π.KFinite K x) (hy : π.KFinite K y) : π.KFinite K (x + y) :=
  (π.res K).finitePart.add_mem hx hy

lemma smul (hx : π.KFinite K x) (c : ℂ) : π.KFinite K (c • x) :=
  (π.res K).finitePart.smul_mem c hx

lemma sub (hx : π.KFinite K x) (hy : π.KFinite K y) : π.KFinite K (x - y) :=
  (π.res K).finitePart.sub_mem hx hy

lemma neg (hx : π.KFinite K x) : π.KFinite K (-x) :=
  (π.res K).finitePart.neg_mem hx

lemma mono (hx : π.KFinite K x) {H : Subgroup G} (h : H ≤ K) : π.KFinite H x :=
  (π.res H).mem_finitePart_of_mem hx (fun g =>
    (π.res K).ρ_mem_cyclic ⟨g, h g.property⟩ x)

lemma ρ (hx : π.KFinite K x) {g : G} (hg : g ∈ K) : π.KFinite K (π.ρ g x) :=
  (π.res K).stable_finitePart ⟨g, hg⟩ hx

end KFinite

end OAI.NumberTheory.Langlands.HilbRep
