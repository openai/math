module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RiserFiber
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Badge
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Asphalt

/-! Full-riser control from a single low rung. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark

open _root_.CategoryTheory AG Space Set Shape

variable {R : Roster} {S : Shape R} {A B : R.Alg}
  (C : S.FullMat (baseAlg R.k))
  {l : ℕ} [NeZero l]

lemma represent (m : ℕ∞) (hm : 0 < m) (x : S.atlas m A) :
    ∃ C, Shape.jet m C = x := jet_surj hm x

lemma lowerRiser {m n : ℕ∞} (h : m ≤ n) (z : R.meadow S.Rung A) :
    (S.forget h).app ((riser (Shape.jet n C)).app z) = (riser (Shape.jet m C)).app z := by
  rw [riser_jet,riser_jet,forgetJet]

lemma start (m : ℕ∞) :
    (riser (Shape.jet m C)).app (A := baseAlg R.k) (fun _ => 0) = Shape.jet m C := by
  erw [← glide_riser (l := 1) (k := 1)]
  exact glide_zero ..

/-- Low center is full-riser starting point. -/
lemma baseWing :
    (wing (Shape.jet l C)).app (Shape.jet l C) = fun _ => 0 :=
  (congrArg (wing (Shape.jet l C)).app (start C _)).symm.trans (riser_wing ..)

lemma baseRung :
    (rung (Shape.jet l C)).app (Shape.jet l C) = fun _ => 0 :=
  (congrArg (rung (Shape.jet l C)).app (start C _)).symm.trans (riser_rung ..)

/-- Rebuild full data on the riser from low atlas data. -/
def climb (l : ℕ) [NeZero l] : S.atlas l ⟶ S.atlas ⊤ :=
  rung (Shape.jet l C) ≫ riser (Shape.jet ⊤ C)

lemma lowClimb (x : S.atlas l A) (h : (wing (Shape.jet l C)).app x = fun _ => 0) :
    (S.forget le_top).app ((climb C l).app x) = x :=
  (lowerRiser C le_top _).trans (riser_of_wing _ x h)

lemma baseClimb : (climb C l).app (Shape.jet l C) = Shape.jet ⊤ C := by
  rw [climb,comp_app,baseRung,start]

variable [IsDomain A]

/-- On the full riser, specializing to rung zero. -/
def Afloat (b : Badge S A) : Prop :=
  ∃ z, b.data = (riser (Shape.jet ⊤ C)).app z ∧
    point z ⊥ ⤳ point (X := R.meadow S.Rung) (A := baseAlg R.k) (fun _ => 0) ⊥

namespace Afloat
variable {C} {b : Badge S A}

set_option backward.isDefEq.respectTransparency.types false in
lemma lands (h : Afloat C b) (m : ℕ∞) :
    point (b.low m) ⊥ ⤳ point (Shape.jet m C) ⊥ := by
  obtain ⟨z,e,t⟩ := h
  have a := t.map (continuous_ptMap (riser (Shape.jet m C)))
  rw [ptMap_point,ptMap_point,start] at a
  rwa [Badge.low,e,lowerRiser]

lemma zero (h : Afloat C b) (l : ℕ) [NeZero l] :
    (wing (Shape.jet l C)).app (b.low l) = fun _ => 0 := by
  obtain ⟨z,e,-⟩ := h
  rw [Badge.low,e,lowerRiser,riser_wing]

lemma full (h : Afloat C b) (l : ℕ) [NeZero l] :
    (climb C l).app (b.low l) = b.data := by
  obtain ⟨z,e,-⟩ := h
  rw [climb,comp_app,Badge.low,e,lowerRiser,riser_rung]

lemma of_climb (x : S.atlas l A) (hx : point x ⊥ ⤳ point (Shape.jet l C) ⊥)
    (e : b.data = (climb C l).app x) : Afloat C b := by
  have h := hx.map (continuous_ptMap (rung (Shape.jet l C)))
  rw [ptMap_point,ptMap_point,baseRung] at h
  exact ⟨_,e,h⟩

end Afloat

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark
