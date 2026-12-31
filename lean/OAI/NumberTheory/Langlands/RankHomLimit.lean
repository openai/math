module

public import OAI.Topology.Langlands.LatticeFiniteLimit
public import OAI.NumberTheory.Langlands.RankHom
public import OAI.NumberTheory.Langlands.RankedLimit
public import Mathlib.Order.Hom.CompleteLattice

/-!
# Continuity of rank-scaled homomorphisms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Topology.Langlands

open Filter _root_.Topology Set

variable {L M : Type*}

section

variable [CompleteLattice L] [TopologicalSpace L] [SupConvergenceClass L]
  [CompleteLattice M] [TopologicalSpace M] [OrderClosedTopology M]

theorem map_sSup_of_continuous {f : L → M} (hf : Continuous f) (hb : f ⊥ = ⊥)
    (hs : ∀ x y, f (x ⊔ y) = f x ⊔ f y) (s : Set L) :
    f (sSup s) = sSup (f '' s) := by
  have hm : Monotone f := fun _ _ h =>
    sup_eq_right.mp (by rw [← hs, sup_eq_right.mpr h])
  apply le_antisymm
  · classical
    rw [sSup_eq_iSup' s]
    refine le_of_tendsto ((hf.tendsto _).comp (tendsto_finset_sup _)) (.of_forall fun u => ?_)
    simp only [Function.comp_apply]
    induction u using Finset.induction with
    | empty => rw [Finset.sup_empty, hb]; exact bot_le
    | insert i u _ ih =>
      rw [Finset.sup_insert, hs]
      exact sup_le (le_sSup (mem_image_of_mem f i.prop)) ih
  · exact sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact hm (le_sSup hx))

theorem map_iSup_of_continuous {ι : Sort*} {f : L → M} (hf : Continuous f) (hb : f ⊥ = ⊥)
    (hs : ∀ x y, f (x ⊔ y) = f x ⊔ f y) (g : ι → L) :
    f (⨆ i, g i) = ⨆ i, f (g i) := by
  rw [iSup, map_sSup_of_continuous hf hb hs, ← range_comp]
  rfl

end

namespace RankHom

section

variable [Lattice L] [BoundedOrder L] [Ranked L] [MetricSpace L] [RankMetric L]
  [Lattice M] [BoundedOrder M] [Ranked M] [MetricSpace M] [RankMetric M]
  (f : RankHom L M)

theorem dist_apply (x y : L) : dist (f x) (f y) = f.scale * dist x y := by
  rw [dist_eq_rdist, dist_eq_rdist, f.rdist_apply]

theorem lipschitz : LipschitzWith ⟨f.scale, f.scale_nonneg⟩ f :=
  LipschitzWith.of_dist_le_mul fun x y => (f.dist_apply x y).le

theorem continuous : Continuous f := f.lipschitz.continuous

end

variable [CompleteLattice L] [Ranked L] [RankCC L]
  [CompleteLattice M] [Ranked M]
  (f : RankHom L M)

open scoped RankMetric

theorem map_sSup (s : Set L) : f (sSup s) = sSup (f '' s) := by
  let := Ranked.metricSpace L
  let := Ranked.metricSpace M
  exact map_sSup_of_continuous f.continuous (map_bot _) (map_sup _) s

theorem map_sInf (s : Set L) : f (sInf s) = sInf (f '' s) := by
  let := Ranked.metricSpace L
  let := Ranked.metricSpace M
  exact map_sSup_of_continuous (L := Lᵒᵈ) (M := Mᵒᵈ) (f := f)
    f.continuous (map_top f.toBoundedLatticeHom) f.map_inf' s

/-- A rank-scaled homomorphism is complete. -/
def toCompleteLatticeHom : CompleteLatticeHom L M where
  toFun := f
  map_sSup' := f.map_sSup
  map_sInf' := f.map_sInf

theorem map_iSup {ι : Sort*} (g : ι → L) : f (⨆ i, g i) = ⨆ i, f (g i) :=
  _root_.map_iSup f.toCompleteLatticeHom g

theorem map_iInf {ι : Sort*} (g : ι → L) : f (⨅ i, g i) = ⨅ i, f (g i) :=
  _root_.map_iInf f.toCompleteLatticeHom g

end OAI.NumberTheory.Langlands.RankHom
