module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Wrapper
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.GmHB
import OAI.NumberTheory.Transcendence.Geo.Betti.Units

/-!
# Betti cohomology of a pointed variety

Cell of the pair (variety, point). Also concentration for the multiplicative group.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Cell

section

variable {S : Scheme.{0}} (s : S.pt ℂ) (R : Type) [Ring R] {X Y : SFT S}
variable (x : SFT.base S ⟶ X)

lemma hb_base_subsingleton {i : ℤ} (hi : i ≠ 0) :
    Subsingleton ((single (SFT.base S)).HB s R i) := by
  have : Nonempty ((SFT.base S).pt s) := ⟨SFT.basePt s⟩
  have := Betti.cohom_subsingleton_contractible (X := (SFT.base S).pt s) (A := R) hi
  exact (singleB s R i (SFT.base S)).injective.subsingleton

lemma hb_single_subsingleton_neg {i : ℤ} (h : i < 0) :
    Subsingleton ((single X).HB s R i) := by
  have := Betti.cohom_subsingleton_neg (X := X.pt s) (A := R) h
  exact (singleB s R i X).injective.subsingleton

lemma surjective_pullB_point (i : ℤ) :
    Function.Surjective (pullB s R i (singleMap x)) := by
  intro y
  refine ⟨pullB s R i (singleMap X.toBase) y, ?_⟩
  have e : x ≫ X.toBase = 𝟙 _ := (SFT.hom_base _).trans (SFT.hom_base _).symm
  unfold pullB
  rw [← pullS_comp_apply, ← singleMap_comp, e, singleMap_id, pullS_id]
  rfl

lemma injective_pullB_inCone_point (i : ℤ) :
    Function.Injective (pullB s R i (inCone (singleMap x))) := by
  refine (injective_iff_map_eq_zero _).mpr fun z h => ?_
  let F := SFT.anFunctor s
  obtain ⟨y, rfl⟩ := (exact_δS_pullS F R (singleMap x) (sub_add_cancel i 1) z).mp h
  exact (exact_pullS_δS F R (singleMap x) (sub_add_cancel i 1) y).mpr
    (surjective_pullB_point s R x _ y)

lemma bijective_pullB_inCone_point {i : ℤ} (hi : i ≠ 0) :
    Function.Bijective (pullB s R i (inCone (singleMap x))) := by
  have := hb_base_subsingleton s R hi
  exact ⟨injective_pullB_inCone_point .., fun y =>
    (exact_pullS_pullS (SFT.anFunctor s) R (singleMap x) i y).mp (Subsingleton.elim ..)⟩

lemma hb_pair_point_subsingleton_neg {i : ℤ} (h : i < 0) :
    Subsingleton ((pair x).HB s R i) := by
  have := hb_single_subsingleton_neg (X := X) s R h
  exact (injective_pullB_inCone_point s R x i).subsingleton

variable [PathConnectedSpace (X.pt s)]

lemma bijective_pullB_singleMap_zero [PathConnectedSpace (Y.pt s)] (f : X ⟶ Y) :
    Function.Bijective (pullB s R 0 (singleMap f)) := by
  let u := Betti.constEquiv (X.pt s) R R ≪≫ₗ (singleB s R 0 X).symm
  let v := Betti.constEquiv (Y.pt s) R R ≪≫ₗ (singleB s R 0 Y).symm
  have e : pullB s R 0 (singleMap f) ∘ v = u := by
    funext y
    apply (singleB s R 0 X).injective
    rw [Function.comp_apply, singleB_pullB]
    unfold v u
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact Betti.pull_constClass (f.an s) y
  rw [← Function.Bijective.of_comp_iff _ v.bijective, e]
  exact u.bijective

lemma hb_pair_point_subsingleton_zero :
    Subsingleton ((pair x).HB s R 0) := by
  have : Nonempty ((SFT.base S).pt s) := ⟨SFT.basePt s⟩
  refine ⟨fun a b => injective_pullB_inCone_point s R x 0
    ((bijective_pullB_singleMap_zero s R x).1 ?_)⟩
  have he := exact_pullS_pullS (SFT.anFunctor s) R (singleMap x) 0
  exact (he.apply_apply_eq_zero a).trans (he.apply_apply_eq_zero b).symm

end

section

variable {k : Type} [CommRing k] (s : (Sp k).pt ℂ) (R : Type) [Ring R]

lemma pathConnectedSpace_pt_Gm : PathConnectedSpace ((Gm k).pt s) :=
  (Gm.anHomeomorph s).symm.surjective.pathConnectedSpace
    (Gm.anHomeomorph s).symm.continuous

lemma hb_Gm_subsingleton {i : ℤ} (h : i ≠ 0) (h' : i ≠ 1) :
    Subsingleton ((single (Gm k)).HB s R i) := by
  let g : C(ℂˣ, (Gm k).pt s) := (Gm.anHomeomorph s).symm
  have := Betti.cohom_subsingleton_units (A := R) h h'
  have := (Betti.pull_qiso_of_homeo (A := R) g (Gm.anHomeomorph s).symm.isHomeomorph i).1.subsingleton
  exact (singleB s R i (Gm k)).injective.subsingleton

lemma hb_pair_Gm_subsingleton (x : SFT.base (Sp k) ⟶ Gm k) {i : ℤ} (h : i ≠ 1) :
    Subsingleton ((pair x).HB s R i) := by
  by_cases hi : i = 0
  · subst i
    have := pathConnectedSpace_pt_Gm s
    exact hb_pair_point_subsingleton_zero s R x
  have := hb_Gm_subsingleton s R hi h
  exact (injective_pullB_inCone_point s R x i).subsingleton

end

end OAI.NumberTheory.Transcendence.Cell
