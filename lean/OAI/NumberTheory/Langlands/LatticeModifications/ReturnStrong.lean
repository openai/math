module

public import OAI.NumberTheory.Langlands.LatticeModifications.AtlasOrientation
import OAI.NumberTheory.Langlands.LatticeModifications.OrientationLaws

/-! # Strong orientations for return legs -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.returnLeg
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {T : Space k} (w : List (Step n E))
  [BM (Space k)] [Biv (Space k)] [JetOrientation p k n E] [JetOrientationLaws p k n E]
  (l : ℕ) (i o : T ⟶ latSpace p k n E)

lemma strong_orientDrop :
    (orientDrop w l i o).Strong (-jetDim n E l : ℤ) :=
  (JetOrientationLaws.strong _).base _

variable {m : ℕ}

lemma strong_orientLower (h : (m : ℕ∞) ≤ l) :
    (orientLower w i o h).Strong (jetDim n E m - jetDim n E l : ℤ) :=
  (JetOrientationLaws.lower _).base _

lemma orientDrop_comp (h : (m : ℕ∞) ≤ l) :
    (orientDrop w m i o).thenAs (orientLower w i o h) (lower_drop ..) =
      orientDrop w l i o := by
  have b := Op.thenAs_base (isoJet.orient ..) (isoJet.orientLower ..) (e := isoJet.lower_ends h)
    (JetOrientationLaws.strong _).rep (JetOrientationLaws.lower h).rep
    (isPullback_drop w _ i o) (isPullback_lower ..) (lower_drop ..) (isPullback_drop w _ i o)
  rw [JetOrientationLaws.composite] at b
  exact b.symm

variable [ChainOrientation p k n E] [ChainOrientationLaws p k n E]

lemma strong_orient :
    (orient w l i o).Strong (-wordDim w + -jetDim n E l : ℤ) :=
  ((chain.orient_strong ..).base _).thenAs (strong_orientDrop ..) _

lemma orient_comp (h : (m : ℕ∞) ≤ l) :
    (orient w m i o).thenAs (orientLower w i o h) (lower_base ..) =
      orient w l i o := by
  rw [orient,orient,Op.assoc _ _ _
      ((chain.orient_strong p k w).base (pb.isPullback _ i)).rep
      (strong_orientDrop w m i o).rep (strong_orientLower w l i o h).rep _ _
      (lower_drop ..) (drop_snd ..), orientDrop_comp]

end OAI.NumberTheory.Langlands.LatticeModifications.returnLeg
