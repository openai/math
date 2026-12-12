module

public import OAI.NumberTheory.Transcendence.MixedTate.MT.Pointed
public import OAI.NumberTheory.Transcendence.MixedTate.AV.MarkCell
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Square
import OAI.NumberTheory.Transcendence.Geo.An.Coprod
import OAI.NumberTheory.Transcendence.Geo.Betti.CellCoprod

/-!
# Two marks

Given two points a, b of X, the cell for X with two marks computes the same
cohomology as the double cone cone(b → cone(a → X)). Construct a map
from the latter to the former.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Cell

section

variable {C D : Type*} [Category* C] [Category* D] {U V X : C}

/-- Two arrows into X, attach cones to kill first a then b. -/
abbrev doublePair (a : U ⟶ X) (b : V ⟶ X) :=
  cone (singleMap b ≫ inCone (singleMap a))

def mapDoublePairIso (F : C ⥤ D) (a : U ⟶ X) (b : V ⟶ X) :
    (doublePair a b).map F ≅ doublePair (F.map a) (F.map b) :=
  mapConeIso F _ ≪≫
    coneIso _ _ (mapSingleIso F V) (mapPairIso F a) (by
      rw [mapMap_comp, Category.assoc, mapPairIso_hom, map_inCone_assoc, inCone_coneMap,
        mapSingleIso_naturality_assoc])

end

section

variable {K : Type*} [Category* K] {A B X Z : Cell K}
  (a : A ⟶ X) (b : B ⟶ X) (p : A ⟶ Z) (q : B ⟶ Z) (u : Z ⟶ X)

/-- Two maps factor through u; map the double cone to cone(u). -/
def doubleToCone (ha : p ≫ u = a) (hb : q ≫ u = b) :
    cone (b ≫ inCone a) ⟶ cone u :=
  let h : 𝟙 A ≫ a = p ≫ u := by simp [ha]
  coneMap _ (coneMap p a (𝟙 A) u h) (q ≫ inCone p) (𝟙 _)
    (by rw [Category.assoc, inCone_coneMap, ← Category.assoc, hb, Category.comp_id]) ≫
    squareToCone p a (𝟙 A) u h u (𝟙 Z) p (by simp) (Category.id_comp _) ha

lemma qiso_pull_doubleToCone (ha hb) (P : Kᵒᵖ ⥤ Cx) (h : (pull P (q ≫ inCone p)).Qiso) :
    (pull P (doubleToCone a b p q u ha hb)).Qiso := by
  have hid (M : Cell K) : (pull P (𝟙 M)).Qiso := Cx.iso_qiso (pullIso P (Iso.refl M))
  unfold doubleToCone
  rw [pull_comp]
  refine (qiso_pull_coneMap P _ _ _ _ _ h (hid _)).comp ?_
  apply qiso_pull_squareToCone
  rw [coneMap_id]
  exact hid _

end

open SFT

variable {S : Scheme.{0}} {X : SFT S} (s : S.pt ℂ) (R : Type) [CommRing R]

lemma bijective_pullB_markIn (I : Type) [Finite I] (i : ℤ) :
    Function.Bijective (fun x (j : I) => pullB s R i (singleMap (markIn S j)) x) :=
  bijective_pullS_single_of_sigma R (anFunctor s) (markIn S)
    (sigmaPtHomeo (fun _ : I => base S) s).isHomeomorph i

variable (x : Option Unit → (base S ⟶ X))

def doublePairToMarks : doublePair (x none) (x (some ())) ⟶ X.markCell x :=
  doubleToCone (singleMap (x none)) (singleMap (x (some ())))
    (singleMap (markIn S none)) (singleMap (markIn S (some ()))) (singleMap (markMap x))
    (by rw [← singleMap_comp, markIn_markMap]) (by rw [← singleMap_comp, markIn_markMap])

private lemma two_maps (i : ℤ) :
    Function.Bijective (pullB s R i
      (singleMap (markIn S (some ())) ≫ inCone (singleMap (markIn S none)))) := by
  unfold pullB
  rw [pullS_comp]
  have m := bijective_pullB_markIn s R (Option Unit) i
  have ex := exact_pullS_pullS (anFunctor s) R
    (singleMap (markIn S (none : Option Unit))) i
  constructor
  · intro u v e
    apply injective_pullB_inCone_point s R _ i
    apply m.1
    funext j
    cases j with
    | none => exact (ex.apply_apply_eq_zero u).trans (ex.apply_apply_eq_zero v).symm
    | some j => exact e
  · intro y
    obtain ⟨z, hz⟩ := m.2 (fun j => match j with | none => 0 | some _ => y)
    obtain ⟨w, rfl⟩ := (ex z).mp (congrFun hz none)
    exact ⟨w, congrFun hz (some ())⟩

lemma doublePairToMarks_bijective (i : ℤ) :
    Function.Bijective (pullB s R i (doublePairToMarks x)) := by
  change Function.Bijective ((pull (Betti.via (anFunctor s) R) (doublePairToMarks x)).H i)
  unfold doublePairToMarks
  exact qiso_pull_doubleToCone _ _ _ _ _ _ _ _ (two_maps s R) i

end OAI.NumberTheory.Transcendence.Cell
