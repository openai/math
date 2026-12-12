module

public import OAI.NumberTheory.Transcendence.Geo.SA.FrameSA
public import OAI.NumberTheory.Transcendence.Geo.Betti.Interior
import OAI.NumberTheory.Transcendence.Geo.Betti.Point
import OAI.NumberTheory.Transcendence.Eff.Finsets

/-! # Perfect replacement of semialgebraic chains

Use a good cover to show effective perfection, by Mayer-Vietoris.
-/

@[expose] public section
noncomputable section

open CategoryTheory Set Topology

namespace OAI.NumberTheory.Transcendence.Effective.FramePerf
open Betti Frame Geo
open scoped BettiEff

/-! ## Excision -/

variable {X : Type} [TopologicalSpace X] [SACoord X] {U V W : Set X}

lemma inclusion_sa (h : U ⊆ V) : SA ∅ (ContinuousMap.inclusion h) :=
  SA.subtype_iff.mpr SA.self.val

def subMap (h : U ⊆ V) : fr U ⟶ fr V :=
  map _ (inclusion_sa h)

lemma sub_comp (h : U ⊆ V) (g : V ⊆ W) :
    subMap h ≫ subMap g = subMap (h.trans g) := by
  unfold subMap map
  rw [← SS.frameMap_comp]
  rfl

def mv (U V : Set X) :
    cone (subMap (inter_subset_left (s := U) (t := V))) ⟶
    cone (subMap (subset_union_right (s := U) (t := V))) :=
  cone.map _ _ (subMap subset_union_left) (subMap inter_subset_right)
    (by rw [sub_comp, sub_comp])

abbrev tincl (h : U ⊆ V) : SA.test ∅ U ⟶ SA.test ∅ V :=
  SA.testHom _ (inclusion_sa h)

lemma reflects_incl (h : U ⊆ V) : Test.Reflects (tincl h) :=
  fun _ _ hs => SA.ok_test.mpr (SA.subtype_iff.mpr (SA.ok_test.mp hs).val)

lemma weak_mv (hu : IsOpen U) (hv : IsOpen V) :
    Weak (mv U V) := by
  intro A _
  refine Test.interior_qiso
    (tincl (inter_subset_left (s := U) (t := V))) (tincl subset_union_right)
    (tincl subset_union_left) (tincl inter_subset_right)
    ?_ (.inclusion subset_union_right) (.inclusion subset_union_left) ?_
    (reflects_incl subset_union_right) (reflects_incl subset_union_left)
    (reflects_incl inter_subset_right) SA.subdivides ?_
  · change TopCart (Set.inclusion (inter_subset_left (s := U) (t := V)))
      (Set.inclusion inter_subset_right)
      (Set.inclusion subset_union_left) (Set.inclusion subset_union_right)
    refine .of_isEmbedding (.inclusion _) (.inclusion _) (continuous_inclusion _) (fun _ => rfl) ?_
    rw [range_inclusion, range_inclusion]
    exact fun x hx => ⟨x.property,hx⟩
  · change ∀ x : ↥(U ∪ V), x ∈ interior (range (Set.inclusion subset_union_right)) ∨
      x ∈ interior (range (Set.inclusion subset_union_left))
    rw [range_inclusion, range_inclusion]
    change ∀ x : ↥(U ∪ V), x ∈ interior (Subtype.val ⁻¹' V) ∨ x ∈ interior (Subtype.val ⁻¹' U)
    rw [(hv.preimage continuous_subtype_val).interior_eq,
      (hu.preimage continuous_subtype_val).interior_eq]
    exact fun x => Or.symm x.property
  · rw [← Test.pull_comp, ← Test.pull_comp]
    rfl

variable [ESATheory]

@[scoped effect] lemma sub_map :
    Can (BSpace X, ALL [SACoord X] (U V : Set X) (h : U ⊆ V),
      frMap (subMap h)) := by
  eff_intro' X U V h
  eff_apply sa_map
  eff_change esa (Set.inclusion h)
  esa_eff

lemma union :
    Can (ESPACE X, ALL U V : Set X,
      esa (fun x => x ∈ U) ⟶ₑ esa (fun x => x ∈ V) ⟶ₑ
      ALL (_ : IsOpen U) (_ : IsOpen V),
      model (fr U) ⟶ₑ model (fr V) ⟶ₑ model (fr ↥(U ∩ V)) ⟶ₑ
      model (fr ↥(U ∪ V))) := by
  eff_intro' X U V hu hv +_ +_ +_
  eff_apply perf_middle (fr V) _ (subMap subset_union_right)
  · eff
  · esa_eff
  · eff
  · eff
  eff_apply perf_right _ _ (mv U V) (weak_mv hu hv)
  · esa_eff
  · esa_eff
  · unfold mv
    eff
  eff_apply perf_cone <;> esa_eff

lemma small :
    Can (ESPACE X, ALL [Subsingleton X], model (fr X)) := by
  eff_intro' X +_
  eff_apply perf_self
  · eff
  eff_intro i
  eff_split
  · eff
  eff_destruct! i with [n] [n]
  · let f (x : SAPoint X) : (fr X).gen (Int.ofNat n) :=
      ⟨.const _ x, x.sa.const⟩
    have hf : Function.Surjective f := fun s =>
      ⟨⟨_,s.property.comp (SA.vertex_sa 0)⟩,
        Subtype.ext (ContinuousMap.ext (fun _ => Subsingleton.elim ..))⟩
    eff_have := esa.finite_points X
    · eff
    eff_apply can_listAll_surj _ _ f hf
    · eff
    · eff_intro x
      eff_change esa (fun _ : simplex n => x.val)
      esa_eff
  · eff_apply can_listAll_empty_type

variable [SATopology]

lemma contractible :
    Can (ESPACE X, ALL _ : Nonempty X → ContractibleSpace X, model (fr X)) := by
  eff_intro' X hx
  eff_cases hn : ∃ _ : X, True
  · eff_apply esa.decide
    esa_eff
  · have := hx ⟨hn.choose⟩
    have : SASpace ∅ X := by esa_sa
    let f := ContinuousMap.const X ()
    have hf : SA ∅ f := show SA ∅ (fun _ : X => ()) by sadef
    eff_apply perf_left _ _ (map f hf)
      (map_weak _ _ (fun _ => pull_qiso_contractible _))
    · unfold f
      esa_eff
    · eff_apply small
      eff
  · have : IsEmpty X := ⟨fun x => hn ⟨x,trivial⟩⟩
    eff_apply small
    eff

lemma cover :
    Can (ESPACE X, INPUT n : ℕ, ALL U : Fin n → Set X,
      (INPUT i, esa (fun x => x ∈ U i)) ⟶ₑ ALL _ : SA.GoodCover ∅ U,
      INPUT s t : Finset (Fin n),
      model (fr ↥((⋂ j ∈ t, U j) ∩ (⋃ i ∈ s, U i)))) := by
  eff_intro' X n U h
  eff_finset_induction i s hi ih
  · eff_intro t
    rw [show (⋃ i ∈ (∅ : Finset (Fin n)), U i) = ∅ by simp, inter_empty]
    eff_apply small
    esa_eff
  eff_intro t
  let T := ⋂ j ∈ t, U j
  let S := ⋃ i ∈ s, U i
  let W := ⋂ j ∈ insert i t, U j
  have hw : W = U i ∩ T := by simp [W,T]
  have e : (⋂ j ∈ t, U j) ∩ (⋃ j ∈ s.cons i hi, U j) = W ∪ (T ∩ S) := by
    rw [hw,inter_comm (U i) T]
    simp [T,S,inter_union_distrib_left]
  rw [e]
  have ho (t : Finset (Fin n)) : IsOpen (⋂ j ∈ t, U j) :=
    isOpen_biInter_finset fun i _ => h.isOpen i
  eff_apply union X W (T ∩ S) (ho _) ((ho _).inter (isOpen_biUnion fun j _ => h.isOpen j))
  · eff
  · unfold W
    esa_eff
  · unfold T S
    esa_eff
  · eff_apply contractible W (fun hn => (h.good _ (Finset.insert_nonempty _ _)
      ⟨hn.some,hn.some.property⟩).space)
    unfold W
    esa_eff
  · eff_apply ih t
    eff
  · rw [show W ∩ (T ∩ S) = W ∩ S by rw [hw,inter_assoc,← inter_assoc T,inter_self, inter_assoc]]
    eff_apply ih (insert i t)
    eff

@[scoped effect] lemma model_space :
    Can (ESPACE X, model (fr X)) := by
  eff_intro' X +_
  let f : C(↥(univ : Set X), X) := ⟨Subtype.val,continuous_subtype_val⟩
  have hf : IsHomeomorph f := (Homeomorph.Set.univ X).isHomeomorph
  have : SASpace ∅ X := by esa_sa
  have : SASpace ∅ ↥(univ : Set X) := by esa_sa
  eff_apply perf_right _ _ (map f SA.self.val)
    (map_weak _ _ fun _ => pull_qiso_of_homeo _ hf)
  · esa_eff
  · eff
  · eff_apply sa_map
    unfold f
    esa_eff
  eff_obtain w hw := esa.good_cover X
  · eff
  let U (i : Fin w.1) := (w.2 i).asSet
  have e : (⋂ j ∈ (∅ : Finset (Fin w.1)), U j) ∩ (⋃ i ∈ Finset.univ, U i) = univ := by
    ext x
    simpa using hw.cover x
  rw [← e]
  eff_apply cover X w.1 U hw Finset.univ ∅
  · eff
  · eff
  · unfold U
    esa_eff
  · eff
  · eff

lemma compute_space :
    Can (ESPACE X, frHData (SS.frame (sing X))) := by
  eff_intro' X +hx
  eff_apply transfer_restriction (fr X) _ _ (restriction X hx.can)
  eff_apply model_data <;> eff

end OAI.NumberTheory.Transcendence.Effective.FramePerf
