module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ShipMass
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FogLamp

/-!
Frame count versus level Haar measure.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Topology.Langlands
open AG AG.Space


open MeasureTheory
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsMulLeftInvariant]
    {H K : Subgroup G}

lemma real_relIndex (h : H ≤ K) (hH : IsCO H) (hK : IsCO K) :
    μ.real K = H.relIndex K * μ.real H := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let Q := K ⧸ H.subgroupOf K
  have : Finite Q := Subgroup.quotient_finite_of_isOpen _ (hH.isOpen.preimage continuous_subtype_val)
  let := Fintype.ofFinite Q
  let t := fun i : Q => (fun x => (i.out : G)⁻¹ * x) ⁻¹' H
  have mem (x : K) i : x.val ∈ t i ↔ i = x := by
    change i.out⁻¹ * x ∈ H.subgroupOf K ↔ _
    rw [← QuotientGroup.eq, QuotientGroup.out_eq']
  have sub i : t i ⊆ K := by
    intro x hx
    have := K.mul_mem i.out.property (h hx)
    change x ∈ K
    simpa only [mul_inv_cancel_left] using this
  have eq : (K : Set G) = ⋃ i, t i :=
    Set.Subset.antisymm (fun x hx => Set.mem_iUnion.mpr ⟨_,(mem ⟨x,hx⟩ _).mpr rfl⟩)
      (Set.iUnion_subset sub)
  have d : Pairwise (Function.onFun Disjoint t) :=
    fun i j ne => Set.disjoint_left.mpr fun x a b =>
      ne (((mem ⟨_,sub i a⟩ i).mp a).trans ((mem _ j).mp b).symm)
  have m i : MeasurableSet (t i) := (hH.isOpen.preimage (by fun_prop)).measurableSet
  have wt i : μ (t i) = μ H := measure_preimage_mul _ _ _
  rw [Measure.real,eq,measure_iUnion d m,tsum_fintype]
  change _ = (Nat.card Q : ℝ) * _
  simp [wt, Nat.card_eq_fintype_card, Measure.real]

lemma Roster.keel (R : Roster) [R.Valid] (t : ℕ) :
    R.massFactor t * R.Haar.real (R.keystone t) = (1:ℝ) := by
  have a : J.levelIndex R.p R.k R.n R.σ t *
      R.toGround.Haar.real (J.congruence R.p R.k R.n R.σ t) = 1 := by
    rw [J.levelIndex, ← real_relIndex _ J.congruence_le_unit (J.isCO_congruence ..) J.Valid.co,
      Ground.Haar,Measure.real,J.Valid.one,ENNReal.toReal_one]
  unfold massFactor
  push_cast
  let k : R.I → Set R.toGround.J := fun _ => J.congruence R.p R.k R.n R.σ t
  change _ * (R.Haar (Set.univ.pi k)).toReal = _
  rw [Haar,Measure.pi_pi,ENNReal.toReal_prod,← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun _ _ => a

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
