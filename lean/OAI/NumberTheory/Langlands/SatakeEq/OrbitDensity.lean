module

public import OAI.NumberTheory.Langlands.SatakeEq.FiniteOrbit
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-! Two-step time density for recurrence arguments. -/

public section

namespace OAI.NumberTheory.Langlands.SatakeEq

open scoped Pointwise

variable {E : Type*} [AddCommGroup E] [Module ℂ E]
  {G H : Type*} [Group G] [Group H]

theorem comp_iff (ρ : G →* Module.End ℂ E) (x : E) (f : H →* G) (s : Set H) :
    FiniteOrbit (ρ.comp f) x s ↔ FiniteOrbit ρ x (f '' s) := by
  unfold FiniteOrbit orbitSpan
  rw [Set.image_image]
  rfl

theorem comp_univ_iff (ρ : G →* Module.End ℂ E) (x : E) (f : H →* G) :
    FiniteOrbit (ρ.comp f) x Set.univ ↔ FiniteOrbit ρ x (Set.range f) := by
  rw [comp_iff, Set.image_univ]

namespace FiniteOrbit

variable {x : E} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem of_single {ρ : (ι → G) →* Module.End ℂ E}
    (h : ∀ i, FiniteOrbit ρ x (Set.range (Pi.mulSingle i))) : FiniteOrbit ρ x Set.univ := by
  let s (t : Finset ι) : Set (ι → G) := {g | ∀ i ∉ t, g i = 1}
  suffices ∀ t, FiniteOrbit ρ x (s t) by
    exact (this Finset.univ).mono (by intro g _ i hi; simp at hi)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    apply finite
    refine (Set.finite_singleton (1 : ι → G)).subset fun g hg ↦ ?_
    exact Set.mem_singleton_iff.mpr (funext fun i ↦ hg i (by simp))
  | @insert i t hi ih =>
    have hc : FiniteOrbit ρ x (Set.range (Pi.mulSingle i) * s t) := by
      apply (h i).mul ih
      rintro _ ⟨g, rfl⟩ f hf
      apply funext
      intro j
      by_cases hj : j = i
      · subst j; simp [hf i hi]
      · simp [hj]
    apply hc.mono
    intro g hg
    let a := (Pi.mulSingle i (g i) : ι → G)
    refine ⟨a, ⟨_, rfl⟩, a⁻¹ * g, ?_, mul_inv_cancel_left ..⟩
    intro j hj
    by_cases he : j = i
    · subst j; simp [a]
    · simp [a, he, hg j (by simp [he, hj])]

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [T2Space E]
  {ρ : G →* Module.End ℂ E}

theorem time (t : Multiplicative ℝ →* G)
    (hc : Continuous fun r : ℝ ↦ ρ (t (.ofAdd r)) x)
    {a b : ℝ} (hab : Irrational (a / b))
    (ha : FiniteOrbit ρ x (Subgroup.zpowers (t (.ofAdd a))))
    (hb : FiniteOrbit ρ x (Subgroup.zpowers (t (.ofAdd b)))) :
    FiniteOrbit ρ x (Set.range t) := by
  have h := ha.mul hb (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact (((Commute.all _ _).map t).zpow_left i).zpow_right j)
  apply of_mem h
  have := h.finiteDimensional
  rintro _ ⟨r, rfl⟩
  change r.toAdd ∈ (fun r : ℝ ↦ ρ (t (.ofAdd r)) x) ⁻¹' ↑(orbitSpan ρ x _)
  refine closure_minimal ?_ ((Submodule.closed_of_finiteDimensional _).preimage hc)
    ((dense_addSubgroupClosure_pair_iff.mpr hab) r.toAdd)
  intro v hv
  obtain ⟨i, j, rfl⟩ := AddSubgroup.mem_closure_pair.mp hv
  apply mem_orbitSpan
  rw [ofAdd_add, ofAdd_zsmul, ofAdd_zsmul, map_mul, map_zpow, map_zpow]
  exact ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩

end FiniteOrbit
end OAI.NumberTheory.Langlands.SatakeEq
