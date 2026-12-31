module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Platform
public import OAI.NumberTheory.Langlands.MeadowOpen
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Increment.WingDepth

/-! Identification of the fiber at wing coordinate zero. -/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

def Ground.meadowZero (G : Ground) (ι : Type) : pt G.k ⟶ G.meadow ι where
  app _ := fun _ => 0
  naturality f _ := funext fun _ => (map_zero (core.map _ f).hom).symm

namespace Shape

open Langlands
open Increment

variable {R : Roster} {S : Shape R} {l : ℕ} [NeZero l]
    (x : S.atlas l (baseAlg R.k)) {A : R.Alg}

private lemma riser_bits (z : R.meadow S.Rung A) :
    (reeds x).app ((riser x).app z) = bits l (rise z) := by
  rw [reeds,riser,←comp_app,Category.assoc,reassoc_of% (shoveIso x).hom_inv_id]
  exact (bit_eq ..).symm

set_option backward.isDefEq.respectTransparency.types false in
lemma riser_rung (z : R.meadow S.Rung A) :
    (rung x).app ((riser x).app z) = z := by
  rw [rung,comp_app,riser_bits]
  funext ⟨⟨b,e,i,j⟩,h⟩
  change (((Gauge.matrix ((rise z).block b) - 1) e i j).digit 0) = _
  rw [rise,shear_entry,dite_eq_left h]
  simp

set_option backward.isDefEq.respectTransparency.types false in
lemma riser_wing (z : R.meadow S.Rung A) :
    (wing x).app ((riser x).app z) = fun _ => 0 := by
  rw [wing,comp_app,riser_bits]
  funext ⟨⟨⟨b,e,i,j⟩,d⟩,h⟩
  change (((Gauge.matrix ((rise z).block b) - 1) e i j).digit d) = 0
  rw [rise,shear_entry]
  split
  · next hd => simp [show d.val ≠ 0 from fun hz => h ⟨hd,hz⟩]
  · simp

lemma ext_rung_wing {y z : S.atlas l A}
    (hr : (rung x).app y = (rung x).app z)
    (hw : (wing x).app y = (wing x).app z) : y = z := by
  have := (reeds_open x).mono
  exact app_injective (reeds x ≫ (S.linked l).inv)
    (Prod.ext hr hw)

lemma riser_of_wing (y : S.atlas l A)
    (h : (wing x).app y = fun _ => 0) :
    (riser x).app ((rung x).app y) = y :=
  ext_rung_wing x (riser_rung ..) ((riser_wing ..).trans h.symm)

lemma riser_fiber :
    IsPullback (riser x) (toPt _) (wing x) (R.meadowZero (S.Wing l)) := by
  refine isPullback_of_app (hom_ext fun _ z => riser_wing x z) ?_ ?_
  · intro A y z h _
    rw [← riser_rung x y, h, riser_rung]
  · intro A y z h
    exact ⟨_,riser_of_wing x y h,rfl⟩

lemma riser_zero : (riser x).app (fun _ => 0) = x := by
  apply ext_rung_wing x
  · erw [riser_rung,rung,comp_app,reeds_center]
    rfl
  · erw [riser_wing,wing,comp_app,reeds_center]
    rfl

lemma pins_open : OpenImm (S.pins l) := by
  have pb : IsPullback
      (prod.map (𝟙 (R.meadow S.Rung)) (S.loftIncl l)) prod.snd prod.snd (S.loftIncl l) := by
    refine isPullback_of_app rfl ?_ ?_
    · intro A y z h h'
      have := congrArg Prod.fst h
      exact Prod.ext this h'
    intro A y z h
    exact ⟨(y.1,z),Prod.ext rfl h.symm,rfl⟩
  exact (loft_open.2.base pb.flip).comp (OpenImm.of_isIso _)

end Shape
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
