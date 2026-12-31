module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Badge
public import OAI.NumberTheory.Langlands.LatticeModifications.Roster
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallAngle
public import OAI.NumberTheory.Langlands.AG.ChowLocalDegree
public import OAI.NumberTheory.Langlands.AG.Cup.Degree

/-!
# Raw degree interface

A weight (effective-dimension-zero degree) on the residual atlas,
compatible with the cup axioms, giving the Haar-normalized wing formula
on each irreducible orbit closure. `WeightLaw` is the target
(`Prop`); `rawDegree` is a weight with this specification if one exists.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
open MeasureTheory

variable {R : Roster}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  (S : Shape R) {l : ℕ} {X : Space R.k}

/-- Wing multiplicity on a test (`X` intended perfect-QP). -/
def wingMoment [NeZero l] (f : X ⟶ S.atlas l) (x : X (baseAlg R.k))
    (z : ECy X (S.overhead l)) : ℚ :=
  localDegree (f ≫ wing (f.app x)) ((ptIso _).hom ≫ ofPoint x)
    (ECy.eval (𝟙 X) z) ((R.meadowOp _).eval (ptClass _))

structure WeightSpec [NeZero l] (μ : Cup.Degree (S.gd l) (S.overhead l)) : Prop where
  valid : μ.Valid
  formula {X : Space R.k} {f : X ⟶ S.atlas l}
    (hx : Cup.Thin (S.gd l) (S.overhead l) f) (hi : IrreducibleSpace X.Pt)
    (x : X (baseAlg R.k)) (b : Badge S (baseAlg R.k)) (hb : b.low l = f.app x)
    (z : ECy X (S.overhead l)) :
    μ.mass f z = (S.wingMoment f x z : ℝ) / R.Haar.real b.stabilizer

open Classical in
@[no_expose]
def rawDegree (l : ℕ) : Cup.Degree (S.gd l) (S.overhead l) :=
  if _hl : NeZero l then
    if e : ∃ μ, S.WeightSpec (l := l) μ then e.choose else ⟨fun _ => 0⟩
  else ⟨fun _ => 0⟩

class WeightLaw : Prop where
  inhabited (l : ℕ) [NeZero l] : ∃ μ, S.WeightSpec (l := l) μ

lemma weight [S.WeightLaw] (l : ℕ) [hl : NeZero l] :
    S.WeightSpec (S.rawDegree l) := by
  have h := WeightLaw.inhabited (S := S) l
  rw [rawDegree,dite_eq_left hl,dite_eq_left h]
  exact h.choose_spec

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
