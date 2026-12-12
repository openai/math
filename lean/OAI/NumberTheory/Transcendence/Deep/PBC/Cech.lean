module

public import OAI.NumberTheory.Transcendence.Deep.Et.Cohom
public import OAI.NumberTheory.Transcendence.Geo.Point.Power
public import Mathlib.GroupTheory.Torsion
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! # Statement: Čech descent of étale cohomology for proper and étale surjections -/

@[expose] public section
noncomputable section
open CategoryTheory

namespace AlgebraicGeometry.SFT

variable {S : Scheme} (A : SFT S) {n : ℕ}

def dropPower (i : Fin (n+1)) : A.power (n+1) ⟶ A.power n :=
  powerLift (fun k => A.powerProj (i.succAbove k))

@[reassoc (attr := simp)]
lemma dropPower_proj (i : Fin (n+1)) (k : Fin n) :
    A.dropPower i ≫ A.powerProj k = A.powerProj (i.succAbove k) :=
  powerLift_proj _ _

@[reassoc (attr := simp)]
lemma dropPower_hom_proj (i : Fin (n+1)) (k : Fin n) :
    (A.dropPower i).hom ≫ (A.powerProj k).hom = (A.powerProj (i.succAbove k)).hom :=
  congrArg Hom.hom (dropPower_proj ..)


lemma dropPower_dropPower {i j : Fin (n+1)} (h : i ≤ j) :
    A.dropPower j.succ ≫ A.dropPower i =
      A.dropPower i.castSucc ≫ A.dropPower j := by
  refine power_ext fun k => ?_
  simp only [Category.assoc, dropPower_proj]
  refine congrArg _ ?_
  cases n with
  | zero => exact k.elim0
  | succ n => exact ConcreteCategory.congr_hom (SimplexCategory.δ_comp_δ h) k

end AlgebraicGeometry.SFT

namespace OAI.NumberTheory.Transcendence
open AlgebraicGeometry
universe u

namespace Et
variable {S : Scheme.{0}} (A : SFT S) (M : Type u) [AddCommGroup M]

attribute [local irreducible] Et.pull
def cech : Cx.Semi (fun n => cochain M (A.power (n+1)).X) where
  face i := pull M (A.dropPower i).hom
  face_face h := by
    rw [← pull_comp, ← pull_comp]
    exact congrArg (pull M) (congrArg SFT.Hom.hom (A.dropPower_dropPower h))

lemma cech_face {n : ℕ} (i : Fin (n+2)) :
    (cech A M).face i = pull M (A.dropPower i).hom := rfl

lemma cech_isAug : (cech A M).IsAug (pull M (A.power 1).π) := by
  simp only [Cx.Semi.IsAug, cech_face, ← pull_comp, SFT.Hom.over]

abbrev toCech : cochain M S ⟶ₖ (cech A M).tot :=
  (cech A M).aug _ (cech_isAug ..)

end Et

class EtCechDescent : Prop where
  proper {S : Scheme.{0}} (A : SFT S) [IsProper A.π] [Surjective A.π]
      {M : Type u} [AddCommGroup M] (h : IsAddTorsion M) :
    (Et.toCech A M).Qiso
  etale {S : Scheme.{0}} (A : SFT S) [Etale A.π] [Surjective A.π]
      (M : Type u) [AddCommGroup M] :
    (Et.toCech A M).Qiso

end OAI.NumberTheory.Transcendence
