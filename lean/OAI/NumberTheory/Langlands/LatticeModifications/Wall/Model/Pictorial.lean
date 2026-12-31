module

public import OAI.NumberTheory.Langlands.AG.QC.Line.Frame
public import OAI.NumberTheory.Langlands.AG.QC.Surjective
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cotangent
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Hrz

/-!
# Cotangent-line quotients on model
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {T : Trait S}

structure Model.Pictorial (X : Model O T) (h : (1 : ℕ∞) ≤ O.level) where
  toOne : GD.Map X.gd (S.gd 1) (X.map ≫ O.base ≫ S.forget h)
  sp : X.farm.gdSp.arr ≫ toOne.arr = (X.special.lowMap h).arr
  Line : S.Panel → ELine X.gd
  q (j : S.Panel) : (EQC.pull toOne).obj (S.cotangent j).eqc ⟶ (Line j).sheaf
  sur (j : S.Panel) : QC.Surjective (q j).hom

namespace Model.Pictorial

variable {X : Model O T} {h : (1 : ℕ∞) ≤ O.level} (P : X.Pictorial h)
  {A B : R.Alg} (x : X.space A) (j : S.Panel)

def columnGen {k : Type} [CommRing k] (Y : Space k) {ι : Type} [Fintype ι] [DecidableEq ι]
    (i : ι) : (QC.column Y ι).Sec where
  eval {A} _ := (Pi.single i (1 : A) : ι → A)
  naturality {A B _ _} φ _ := funext fun j => by
    change φ.hom ((Pi.single i 1 : ι → A) j) = (Pi.single i 1 : ι → B) j
    simp [Pi.single_apply,apply_ite φ.hom]

def basisImg (i : ((S.profile j.1).step j.2).UpperIdx) : (P.Line j).val.sheaf.Sec :=
  (columnGen X.space i).map (P.q j).hom

/-- Vector of images, in the requested frame of the quotient. -/
def v (e : (P.Line j).val.Frame x)
    (i : ((S.profile j.1).step j.2).UpperIdx) : A :=
  e.coeff ((P.basisImg j i).eval x)

lemma v_map (e : (P.Line j).val.Frame x) (φ : A ⟶ B) (y : X.space B) (h : X.space.map φ x = y)
    (i : ((S.profile j.1).step j.2).UpperIdx) :
    P.v y j (e.map φ h) i = φ (P.v x j e i) := by
  rw [v, v, ← (P.basisImg j i).naturality φ h, e.coeff_map]

lemma coeff_q (e : (P.Line j).val.Frame x) (w : ((S.profile j.1).step j.2).UpperIdx → A) :
    e.coeff ((P.q j).hom.app x w) = P.v x j e ⬝ᵥ w := by
  let f : (((S.profile j.1).step j.2).UpperIdx → A) →ₗ[A] A := e.coeffL.toLinearMap.comp ((P.q j).hom.appL x)
  change f w = ∑ i, f (Pi.single i 1) * w i
  conv_lhs => rw [show w = ∑ i, w i • Pi.single i 1 from by
    ext i
    simp [Pi.single_apply]]
  simp only [map_sum,map_smul,smul_eq_mul,mul_comm]

lemma unimodular (e : (P.Line j).val.Frame x) :
    ∃ w, P.v x j e ⬝ᵥ w = 1 := by
  obtain ⟨w,hw⟩ := P.sur j x e.vec
  exact ⟨w, by erw [← coeff_q, hw]; simp⟩

lemma pivot [IsLocalRing A] (e : (P.Line j).val.Frame x) :
    ∃ i, IsUnit (P.v x j e i) := by
  by_contra! H
  obtain ⟨w,hw⟩ := P.unimodular x j e
  let m := IsLocalRing.maximalIdeal A
  have bad : (1 : A) ∈ m := by
    rw [← hw,dotProduct]
    exact m.sum_mem fun i _ => Ideal.mul_mem_right _ _ (H i)
  exact bad isUnit_one

end Model.Pictorial

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
