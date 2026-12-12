module

public import OAI.NumberTheory.Transcendence.Arith.Local.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.Topology.Algebra.Group.Matrix

import OAI.NumberTheory.Transcendence.Arith.Local.Place
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Compact linear groups over the algebraic closure of ℚp

Defined over a finite extension, by Baire.
-/

namespace OAI.NumberTheory.Transcendence.Modularity

open Arith Arith.Local Matrix IntermediateField

variable {p : Nat.Primes}

public theorem finite_field_cover :
    ∃ K : Finset qbar → IntermediateField ℚ_[p] (Qpbar p),
      Monotone K ∧ (∀ s, FiniteDimensional ℚ_[p] (K s)) ∧
      ∀ x : Qpbar p, ∃ s, x ∈ K s := by
  classical
  let ι : qbar →+* Qpbar p := Classical.ofNonempty
  let K (s : Finset qbar) := adjoin ℚ_[p] ((s.image ι : Finset _) : Set (Qpbar p))
  have hm : Monotone K := fun _ _ h => adjoin.mono _ _ _ <| Finset.image_mono _ h
  refine ⟨K, hm, fun s => finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x), fun x => ?_⟩
  have e : (⨆ s, K s).fixingSubgroup = ⊥ := by
    apply le_bot_iff.mp
    intro g hg
    change g = 1
    apply resQ_injective ι
    rw [map_one]
    ext y : 1
    apply ι.injective
    rw [resQ_apply]
    exact IntermediateField.mem_fixingSubgroup_iff .. |>.mp hg (ι y) <|
      le_iSup K {y} <| subset_adjoin _ _ <| Finset.mem_image_of_mem _ (Finset.mem_singleton_self y)
  have hx : x ∈ (⨆ s, K s) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup (⨆ s, K s), e, fixedField_bot]
    exact mem_top
  rwa [← SetLike.mem_coe, coe_iSup_of_directed hm.directed_le,
    Set.mem_iUnion] at hx

/-- A compact linear group here is defined over a finite extension. -/
public theorem finite_field_matrix {G ι : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [Fintype ι] [DecidableEq ι] (f : G →* Matrix ι ι (Qpbar p)) (hf : Continuous f) :
    ∃ K : IntermediateField ℚ_[p] (Qpbar p), FiniteDimensional ℚ_[p] K ∧
      ∀ g i j, f g i j ∈ K := by
  classical
  obtain ⟨K, hm, hfd, ha⟩ := finite_field_cover (p := p)
  let X (s : Finset qbar) := {g | ∀ i j, f g i j ∈ K s}
  have hX (g : G) : ∃ s, g ∈ X s := by
    choose t ht using fun ij : ι × ι => ha (f g ij.1 ij.2)
    obtain ⟨s,h⟩ := Finite.exists_le t
    exact ⟨s, fun i j => hm (h (i,j)) (ht (i,j))⟩
  have hc (s) : IsClosed (X s) := by
    have : FiniteDimensional ℚ_[p] (K s).toSubmodule := hfd s
    simp only [X, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      (K s).toSubmodule.closed_of_finiteDimensional.preimage
        (show Continuous (fun g => f g i j) from by fun_prop)
  have : Countable qbar :=
    Cardinal.mk_le_aleph0_iff.mp ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ qbar).trans
      (max_le Cardinal.mkRat.le le_rfl))
  obtain ⟨s,g,hg⟩ := nonempty_interior_of_iUnion_of_closed hc
    (Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr (hX x))
  let U (y : G) := (fun x => y⁻¹ * x) ⁻¹' interior (X s)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U
    (fun y => isOpen_interior.preimage <| continuous_const.mul continuous_id')
    (fun x _ => Set.mem_iUnion.mpr ⟨x*g⁻¹, by simpa [U] using hg⟩)
  choose b hb using fun y : t => hX y
  obtain ⟨r, hr⟩ := Finite.exists_le b
  refine ⟨K (r ⊔ s), hfd _, fun x i j => ?_⟩
  obtain ⟨y,hyt,hy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  have h : y⁻¹ * x ∈ X s := interior_subset hy
  rw [← mul_inv_cancel_left y x, map_mul, Matrix.mul_apply]
  exact sum_mem fun k _ => mul_mem
    (hm ((hr _).trans le_sup_left) (hb ⟨y,hyt⟩ i k))
    (hm le_sup_right (h k j))

end OAI.NumberTheory.Transcendence.Modularity
