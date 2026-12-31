module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.CenterBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Regalia.Regalia
public import OAI.NumberTheory.Langlands.LatticeModifications.MosaicNormal
import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.NPoly
import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.NormalLaws

/-!
# Regalia of bare centers

The bigger-lattice quotient line class is represented by minus
the width letter at a down step, plus that letter at an up step.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

open MvPolynomial

variable {R : Roster} {S : Shape R} (c : S.Center) {A : Type*}

def lining [Neg A] (x : S.Panel → A) (i : Fin c.profile.word.length) : A :=
  if (c.profile.word.get i).down then -x ⟨c.i,.inl i⟩ else x ⟨c.i,.inl i⟩

def ermine : Regalia S.Panel :=
  ⟨c.a.normal (c.lining (X ∘ some)) (X none)⟩

lemma ermine_normal [CommRing A] [Algebra ℚ A] (x : S.Panel → A) (d) :
    c.ermine.normal x d = c.a.normal (c.lining x) d := by
  unfold Regalia.normal
  change aeval _ (c.a.normal _ _) = _
  rw [← AlgHom.coe_toRingHom,Mosaic.map_normal]
  congr 1
  · funext i
    simp only [Function.comp_apply,lining]
    split <;> simp
  · simp

lemma ermine_homog : c.ermine.Homog c.a.dim := by
  apply c.a.homogeneous_normal _ _ _ (isHomogeneous_X ..)
  intro i
  rw [lining]
  split
  · exact (isHomogeneous_X ..).neg
  exact isHomogeneous_X ..


lemma ermine_monic : c.ermine.Monic c.a.dim := by
  rw [Regalia.Monic,ermine_normal,← Mosaic.normal_empty]
  congr 1
  ext i
  simp [lining]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
