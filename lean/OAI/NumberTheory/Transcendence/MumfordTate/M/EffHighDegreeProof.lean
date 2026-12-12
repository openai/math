module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.EffHighDegree
public import OAI.NumberTheory.Transcendence.Geo.SA.EffAn
public import OAI.NumberTheory.Transcendence.Geo.SA.EffTopology
import OAI.NumberTheory.Transcendence.MumfordTate.A.CodecCell
import OAI.NumberTheory.Transcendence.Geo.Betti.Units
import OAI.NumberTheory.Transcendence.Geo.Betti.Wrapper

/-!
# Effective degree bound from good covers
-/

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Measurement

open AlgebraicGeometry Effective Codec Betti Geo Set

/-- Applying finite gluing (cf. Spaces) but counting the degrees. -/
private lemma small_of_goodCover {X : Type} [SACoord X] [TopologicalSpace X]
    {n : ℕ} {U : Fin n → Set X} (h : SA.GoodCover ∅ U) : SmallMV X n := by
  have main (s t : Finset (Fin n)) :
      SmallMV ↥((⋃ i ∈ s, U i) ∩ ⋂ j ∈ t, U j) s.card := by
    induction s using Finset.induction_on generalizing t with
    | empty =>
      rw [show (⋃ i ∈ (∅ : Finset (Fin n)), U i) = ∅ by simp, empty_inter]
      exact .empty
    | @insert i s hi ih =>
      have eqS : (⋃ j ∈ insert i s, U j) = U i ∪ ⋃ j ∈ s, U j := by simp
      have eqT : (⋂ j ∈ insert i t, U j) = U i ∩ ⋂ j ∈ t, U j := by simp
      have os : IsOpen (⋃ j ∈ s, U j) :=
        isOpen_iUnion fun j => isOpen_iUnion fun _ => h.isOpen j
      have ot : IsOpen (⋂ j ∈ t, U j) :=
        isOpen_biInter_finset fun j _ => h.isOpen j
      rw [eqS, union_inter_distrib_right, Finset.card_insert_of_notMem hi]
      apply SmallMV.union ((h.isOpen i).inter ot) (os.inter ot)
      · rw [← eqT]
        rcases (⋂ j ∈ insert i t, U j).eq_empty_or_nonempty with e|ne
        · rw [e]; exact .empty
        · have := (h.good _ (Finset.insert_nonempty ..) ne).space
          exact SmallMV.contractible.mono (by omega)
      · exact (ih _).mono (by omega)
      · have aux (x y z : Set X) : (x ∩ z) ∩ (y ∩ z) = y ∩ (x ∩ z) := by
          rw [inter_left_comm, inter_assoc, inter_self]
        rw [aux, ← eqT]
        exact (ih _).mono (by omega)
  have eq : (⋃ i, U i) = univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr (h.cover x)
  have e : (⋃ i ∈ Finset.univ, U i) ∩ (⋂ j ∈ (∅ : Finset (Fin n)), U j) = univ := by
    simp [eq]
  have a := main Finset.univ ∅
  rw [e, Finset.card_univ, Fintype.card_fin] at a
  exact a.homeomorph (Homeomorph.Set.univ X)

private lemma HDinternal [AnSA] [SATopology] :
    Can (ESCH ℚ X, FIND n, DegreeBound X n) := by
  eff_intro X _ _
  eff_obtain u hu := esa.good_cover (X.pt (Sp.pt (algebraMap ℚ ℂ)))
  · esa_eff
  eff_use u.1
  · eff
  intro i hi
  suffices Subsingleton (cohom ℚ (X.pt (Sp.pt (algebraMap ℚ ℂ))) i) from
    (Cell.singleB _ _ _ _).injective.subsingleton
  rcases hi with hi|hi
  · exact cohom_subsingleton_neg hi
  · exact (small_of_goodCover hu).vanishing _ _ hi

public theorem EffectiveDegreeBound.assemblyStep [AnSA] [SATopology] :
    EffectiveDegreeBound where
  internal := HDinternal
  external := by
    apply algorithm
    eff_intro X _
    eff_apply encode (FIND n, DegreeBound X.obj n)
    · eff
    eff_apply HDinternal X.obj
    eff_apply decode (.scheme .rat X.obj) <;> eff

end OAI.NumberTheory.Transcendence.MumfordTate.M.Measurement
