module

public import OAI.NumberTheory.Langlands.SatakeEq.Motion

import OAI.NumberTheory.Langlands.QuotientSeparation
import OAI.NumberTheory.Langlands.FinPlace.OverPrime

/-! Semantic checks on level and place conventions for P6 (and P5). -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward

open _root_.Filter Topology

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

theorem levels_neBot : (atTop (α := LieQuotient K)).NeBot := inferInstance

theorem levels_field :
    ∀ᶠ q : LieQuotient K in atTop, (q.kernel : Set K) ⊆ KF K ι := by
  obtain ⟨q,hq⟩ := LieQuotient.exists_kernel_subset ((KF K ι).isOpen.mem_nhds
    (show (1:K) ∈ KF K ι from (KF K ι).one_mem))
  filter_upwards [eventually_ge_atTop q] with r hr k hk
  exact hq (LieQuotient.le_iff.mp hr hk)

/-- Omitting finite places = omitting rational primes. -/
theorem omission (P : FinPlace F → Prop) :
    (∀ᶠ v in cofinite, P v) ↔ ∀ᶠ p in cofinite, ∀ v : FinPlace F, v.p = p → P v := by
  rw [eventually_cofinite, eventually_cofinite]
  constructor
  · intro h
    refine (h.image FinPlace.p).subset ?_
    intro p hp
    simp only [Set.mem_ofPred_eq, not_forall] at hp
    obtain ⟨v,hv,h⟩ := hp
    exact ⟨v,h,hv⟩
  · intro h
    refine (h.biUnion (fun p _ ↦ FinPlace.finite_over F p)).subset ?_
    intro v hv
    exact Set.mem_biUnion (show v.p ∈ {p | ¬ ∀ w : FinPlace F, w.p = p → P w}
      from fun h ↦ hv (h v rfl)) rfl

include ι in
theorem degree_neBot [Stabilizers K] [PrimeDistribution K] : (degreeOne F).NeBot := by
  rw [neBot_iff]
  intro h
  obtain ⟨_,_,hv,_⟩ := (PrimeDistribution.hits ι
    (isOpen_univ (X := ZF K ι)) Set.univ_nonempty
    (show ∅ ∈ degreeOne F by simp [h])).exists
  exact hv

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward
