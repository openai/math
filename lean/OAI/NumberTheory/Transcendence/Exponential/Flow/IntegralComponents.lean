module

public import OAI.NumberTheory.Transcendence.Exponential.Flow.FieldComparison
public import OAI.NumberTheory.Transcendence.Geo.SA.Topology
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields

/-! # Arithmetic convention with or without identity components

Compactly, via finite good covers of semialgebraic spaces.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Flow

open Groups Matrix Bridge RealGroup Geo

namespace RealGroup

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Subgroup in
private lemma commensurable_iff {X Y : Type} [Group X] [Group Y]
    (f : X →* Y) (hf : Function.Injective f) (idx : f.range.FiniteIndex)
    (Γ : Subgroup X) (Δ : Subgroup Y) :
    Γ.Commensurable (Δ.comap f) ↔ (Γ.map f).Commensurable Δ := by
  have : ((Δ.comap f).map f).Commensurable Δ := by
    rw [map_comap_eq]
    exact ⟨by
      rw [isFiniteRelIndex_iff_relIndex_ne_zero, inf_relIndex_right]
      exact mt index_eq_zero_of_relIndex_eq_zero idx.index_ne_zero,
      by
        rw [isFiniteRelIndex_iff_relIndex_ne_zero, relIndex_eq_one.mpr inf_le_right]
        exact one_ne_zero⟩
  rw [show Γ.Commensurable (Δ.comap f) ↔
      (Γ.map f).Commensurable ((Δ.comap f).map f) by
    simp only [Commensurable, isFiniteRelIndex_iff_relIndex_ne_zero,
      relIndex_map_map_of_injective _ _ hf]]
  exact ⟨(·.trans this), (·.trans this.symm)⟩

open Topology

private lemma finite_of_sa [SATopology]
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {X : Type} [TopologicalSpace X] [SACoord X] [SASpace Set.univ X]
    (f : X → H) (hc : Continuous f) (hs : Function.Surjective f) :
    (Subgroup.connectedComponentOfOne H).FiniteIndex := by
  obtain ⟨n, U, hu⟩ := SATopology.exists_good_cover Set.univ X
  let q : X → H ⧸ Subgroup.connectedComponentOfOne H := fun x => ↑(f x)
  have h : ∀ i, (q '' U i).Subsingleton := by
    rintro i _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have := (hu.contractible i ⟨x, hx⟩).space
    apply QuotientGroup.eq.mpr
    exact (isPreconnected_range (show Continuous (fun z : U i => (f x)⁻¹ * f z)
        by fun_prop)).subset_connectedComponent
      (x := 1) ⟨⟨x, hx⟩, inv_mul_cancel _⟩ ⟨⟨y, hy⟩, rfl⟩
  rw [Subgroup.finiteIndex_iff_finite_quotient, ← Set.finite_univ_iff]
  refine (Set.finite_iUnion (fun i => (h i).finite)).subset ?_
  intro z _
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective z
  obtain ⟨x,rfl⟩ := hs g
  obtain ⟨i,hx⟩ := hu.cover x
  exact Set.mem_iUnion.mpr ⟨i, x, hx, rfl⟩

private lemma finite_realPoints [SATopology]
    (G : Subgroup (GL ι ℂ)) (hG : CutOut ℚ (G : Set (GL ι ℂ))) :
    (Subgroup.connectedComponentOfOne (realPoints G)).FiniteIndex := by
  let I := GLRelations ℚ (G : Set (GL ι ℂ))
  let P (x : Bool × ι × ι → ℝ) := ∀ p ∈ I, MvPolynomial.aeval x p = 0
  have sa : SA Set.univ P := by
    obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
    have test : SA Set.univ (fun x : Bool × ι × ι → ℝ =>
        ∀ p ∈ s, MvPolynomial.aeval x p = 0) :=
      SA.forall_mem_finset fun p _ =>
        (SA.mv_aeval p SA.self (fun _ => SA.const_univ)).eq SA.const_univ
    exact test.congr' fun x => by
      change _ ↔ I ≤ RingHom.ker (MvPolynomial.aeval x)
      rw [← hs, Submodule.span_le]
      rfl
  let M (x : Subtype P) (b : Bool) : Matrix ι ι ℝ :=
    of fun i j => x.val (b, i, j)
  have e (x : Subtype P) (b : Bool) : M x b * M x (!b) = 1 := by
    ext i j
    simpa [M, mul_apply, glVars, one_apply, sub_eq_zero] using
      x.property _ (glVars_mul_mem_GLRelations ℚ _ b i j)
  let g (x : Subtype P) : GL ι ℝ := ⟨_, _, e x false, e x true⟩
  have entries (x : Subtype P) : glEntries (g x) = x.val := by
    funext ⟨b,i,j⟩; cases b <;> rfl

  let i := IsScalarTower.toAlgHom ℚ ℝ ℂ
  let j := GeneralLinearGroup.map (n := ι) i.toRingHom
  have gm (x : Subtype P) : g x ∈ realPoints G := hG (j (g x)) fun p hp => by
    rw [aeval_glEntries_map i, entries, x.property _ hp, map_zero]
  have := SASpace.subtype sa
  refine finite_of_sa (fun x => ⟨g x, gm x⟩) ?_ ?_
  · apply Continuous.subtype_mk
    have c (b) : Continuous (fun x => M x b) :=
      continuous_matrix fun _ _ => by
        dsimp [M]
        exact (continuous_apply _).comp continuous_subtype_val
    exact Units.continuous_iff.mpr ⟨c false, c true⟩
  · intro y
    have : P (glEntries y.val) := by
      intro p hp
      apply (show Function.Injective i from i.injective)
      rw [← aeval_glEntries_map, map_zero]
      exact mem_GLRelations.mp hp (j y.val) y.property
    exact ⟨⟨_, this⟩, Subtype.ext (Units.ext rfl)⟩

end RealGroup

open Subgroup in
public theorem IntegralComponentComparison.of_hypotheses [SATopology] :
    IntegralComponentComparison := by
  intro ι _ _ G hG
  have h : ((realCC G).subgroupOf (realPoints G)).FiniteIndex := by
    unfold realCC subgroupOf
    rw [comap_map_eq_self_of_injective Subtype.val_injective]
    exact finite_realPoints G hG
  exact ⟨h, fun Γ =>
    commensurable_iff _ (inclusion_injective (realCC_le_realPoints G))
      (by rwa [inclusion_range]) Γ (integralPoints (realPoints G))⟩

public theorem integralComponent_comparison : IntegralComponentComparison :=
  @IntegralComponentComparison.of_hypotheses
    (@Geo.SATopology.assembled)

end OAI.NumberTheory.Transcendence.Exponential.Flow
