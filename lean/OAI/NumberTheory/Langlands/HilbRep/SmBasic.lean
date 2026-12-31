module

public import OAI.NumberTheory.Langlands.HilbRep.Sm
public import OAI.NumberTheory.Langlands.HilbRep.HilbRepAverage
public import OAI.NumberTheory.Langlands.SmRep.AvgDefs
public import OAI.Topology.Langlands.CompactOpen
import OAI.NumberTheory.Langlands.SmRep.Admissible
import OAI.NumberTheory.Langlands.SmRep.Irred

/-!
# Smooth part of a representation of a locally profinite group

Fixed spaces, averaging, density, automatic surjectivity,
and irreducibility in the admissible case.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Langlands.HilbRep

open Topology.Langlands

variable {G : Type} [Group G] [TopologicalSpace G] (π : HilbRep G)
  {K : Subgroup G}

lemma fixed_le_smSub (hK : IsOpen (K : Set G)) : π.fixed K ≤ π.smSub :=
  fun _ hx => (π.mem_smSub).mpr (mem_of_superset (hK.mem_nhds K.one_mem) (fun g => hx g))

variable [IsTopologicalGroup G]

lemma smVal_mem_fixed_iff (x : π.sm) :
    π.smVal x ∈ π.fixed K ↔ x ∈ π.sm.fixed K :=
  ⟨fun h g hg => π.smVal_injective (h g hg),
    fun h g hg => congrArg π.smVal (h g hg)⟩

/-- Open-subgroup fixed spaces are preserved by smooth part. -/
def smFixedEquiv (hK : IsOpen (K : Set G)) :
    π.sm.fixed K ≃ₗ[ℂ] π.fixed K where
  toFun x := ⟨π.smVal x, (π.smVal_mem_fixed_iff _).mpr x.property⟩
  invFun y :=
    let x : π.sm := (⟨y, π.fixed_le_smSub hK y.property⟩ : π.smSub)
    ⟨x, (π.smVal_mem_fixed_iff _).mp y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma sm_fixed_ne_bot_iff (hK : IsOpen (K : Set G)) :
    π.sm.fixed K ≠ ⊥ ↔ π.fixed K ≠ ⊥ := by
  rw [← Submodule.nontrivial_iff_ne_bot, ← Submodule.nontrivial_iff_ne_bot]
  exact (π.smFixedEquiv hK).toEquiv.nontrivial_congr

lemma sm_admissible_iff :
    π.sm.Admissible ↔
      ∀ K : Subgroup G, IsOpen (K : Set G) → FiniteDimensional ℂ (π.fixed K) := by
  refine forall₂_congr (fun K hK => ⟨?_, ?_⟩)
  · intro h
    exact Module.Finite.equiv (π.smFixedEquiv hK)
  · intro h
    exact Module.Finite.equiv (π.smFixedEquiv hK).symm

lemma smVal_avg (hK : IsCompact (K : Set G)) (x : π.sm) :
    π.smVal (π.sm.avg K x) = (π.res K).avg (π.smVal x) := by
  have := isCompact_iff_compactSpace.mp hK
  have hx := (π.smVal_mem_fixed_iff _).mpr (π.sm.avg_mem hK x)
  rw [← π.avg_of_mem_fixed _ hx]
  exact π.sm.test_avg hK ((π.res K).avg.toLinearMap.comp π.smVal) x
    (fun k hk => (π.res K).avg_ρ ⟨k, hk⟩ (π.smVal x))

/-- Lift to smooth part. -/
def smLift {τ : SmRep G} (T : τ →ₗ[ℂ] π)
    (h : ∀ g x, T (τ.ρ g x) = π.ρ g (T x)) : τ.Hom π.sm where
  toLinearMap := T.codRestrict π.smSub fun x =>
    (τ.smooth x).mono fun g hg => (h g x).symm.trans (congrArg T hg)
  comm' g x := π.smVal_injective (h g x)

variable {π} in
/-- Smooth part of a morphism. -/
def smMap {σ : HilbRep G} {L : Type*} [FunLike L π σ] [LinearMapClass L ℂ π σ]
    (T : L) (h : π.Intertwines σ T) : π.sm.Hom σ.sm :=
  σ.smLift ((T : π →ₗ[ℂ] σ).comp π.smVal) fun g _ => h g _

lemma IsIso.sm {π σ : HilbRep G} (h : π.IsIso σ) : π.sm.IsIso σ.sm := by
  obtain ⟨e, he⟩ := h
  refine ⟨(smMap e he).ofBijective ⟨?_, ?_⟩⟩
  · intro x y h
    exact π.smVal_injective (e.injective (congrArg σ.smVal h))
  · exact fun y => ⟨smMap e.symm he.symm y, σ.smVal_injective (e.apply_symm_apply _)⟩

variable [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

lemma mem_closure_of_avg {S : Set π} (x : π)
    (h : ∀ K : Subgroup G, IsCO K → (π.res K).avg x ∈ S) : x ∈ closure S := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have ht : Tendsto (fun g => π.ρ g x) (𝓝 1) (𝓝 x) := by
    simpa only [ρ_one] using (π.continuous_ρ x).tendsto 1
  obtain ⟨K, hK, hh⟩ := exists_isCO_le
    (ht (Metric.closedBall_mem_nhds x (half_pos hε)))
  have := isCompact_iff_compactSpace.mp hK.isCompact
  refine ⟨_, h K hK, ?_⟩
  rw [dist_comm]
  exact ((π.res K).dist_avg_le (fun g => hh g.property)).trans_lt (half_lt_self hε)

lemma dense_smSub : Dense (π.smSub : Set π) := by
  intro x
  refine π.mem_closure_of_avg x fun K hK => ?_
  have := isCompact_iff_compactSpace.mp hK.isCompact
  exact π.fixed_le_smSub hK.isOpen (π.avg_mem_fixed K x)

lemma denseRange_smVal : DenseRange π.smVal :=
  π.dense_smSub.mono (fun _ hx => ⟨(⟨_, hx⟩ : π.smSub), rfl⟩)

lemma sm_nontrivial [Nontrivial π] : Nontrivial π.sm := by
  obtain ⟨x, hx⟩ := exists_ne (0 : π)
  obtain ⟨_, hy, y, rfl⟩ := mem_closure_iff.mp (π.denseRange_smVal x)
    {y | y ≠ 0} (isOpen_ne_fun continuous_id continuous_const) hx
  exact ⟨y, 0, fun he => hy ((congrArg π.smVal he).trans (map_zero _))⟩

lemma surjective_of_denseRange_smVal {τ : SmRep G} (ha : τ.Admissible)
    (T : τ.Hom π.sm) (hd : DenseRange (π.smVal ∘ T)) :
    Function.Surjective T := by
  intro y
  obtain ⟨K, hK, hy⟩ := π.sm.exists_isCO_fixed y
  have := isCompact_iff_compactSpace.mp hK.isCompact
  have := ha K hK.isOpen
  let L := π.smVal.comp (T.toLinearMap.comp (τ.fixed K).subtype)
  have hm (x) : (π.res K).avg x ∈ L.range := by
    refine hd.induction_on x (L.range.closed_of_finiteDimensional.preimage (π.res K).avg.continuous)
      (fun z => ?_)
    refine ⟨⟨_, τ.avg_mem hK.isCompact z⟩, ?_⟩
    change π.smVal (T (τ.avg K z)) = _
    rw [T.map_avg hK.isCompact, π.smVal_avg hK.isCompact]
    rfl
  obtain ⟨z, hz⟩ := hm (π.smVal y)
  exact ⟨z, π.smVal_injective (hz.trans (π.avg_of_mem_fixed K
    ((π.smVal_mem_fixed_iff y).mpr hy)))⟩

lemma irred_of_sm (hi : π.sm.Irred) : π.Irred := by
  have := hi.nontrivial
  refine ⟨π.smVal_injective.nontrivial, ?_⟩
  intro S hc hs
  let R : π.sm.Sub := ⟨S.comap π.smVal, fun g => hs g⟩
  rcases hi.eq_bot_or_eq_top R with h|h
  · left
    refine le_bot_iff.mp ?_
    intro x hx
    refine isClosed_singleton.closure_subset (π.mem_closure_of_avg (S := {0}) x ?_)
    intro K hK
    have := isCompact_iff_compactSpace.mp hK.isCompact
    let y : π.sm := (⟨_, π.fixed_le_smSub hK.isOpen (π.avg_mem_fixed K x)⟩ : π.smSub)
    have hy : y ∈ R := (π.res K).avg_mem hc (fun g => hs g hx)
    rw [h] at hy
    exact congrArg π.smVal (show y = 0 from hy)
  · right
    have ht (x) : x ∈ S := π.denseRange_smVal.induction_on x hc (fun y =>
      show y ∈ R from h.ge True.intro)
    exact top_le_iff.mp (fun x _ => ht x)

lemma Irred.sm {π : HilbRep G} (hi : π.Irred) (ha : π.sm.Admissible) : π.sm.Irred := by
  have := hi.nontrivial
  refine π.sm.irred_iff.mpr ⟨π.sm_nontrivial, fun S => or_iff_not_imp_left.mpr fun h => ?_⟩
  obtain ⟨x, hx, hn⟩ := S.ne_bot_iff.mp h
  let L := π.smVal.comp S.incl.toLinearMap
  have hs : π.Stable L.range := by
    rintro g _ ⟨y, rfl⟩
    exact ⟨(π.sm.sub S).ρ g y, rfl⟩
  have hne : L.range ≠ ⊥ := by
    intro e
    have hm : π.smVal x ∈ L.range := ⟨⟨x, hx⟩, rfl⟩
    rw [e] at hm
    exact hn (π.smVal_injective hm)
  have ht := π.surjective_of_denseRange_smVal
    (ha.of_injective S.ses.injective) S.incl (hi.dense hs hne)
  refine top_le_iff.mp ?_
  intro x _
  obtain ⟨y, rfl⟩ := ht x
  exact (y : S.toSubmodule).property

end OAI.NumberTheory.Langlands.HilbRep
