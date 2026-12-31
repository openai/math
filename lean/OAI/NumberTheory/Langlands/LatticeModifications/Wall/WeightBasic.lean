module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Quote
public import OAI.NumberTheory.Langlands.Plaques.WeightAction
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkCH.Classes

/-!
# WT rule

Marked weight evaluation at a stamp. We totalize the operation;
its specifications apply only under the stated validity conditions.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG

def Roster.wtDiag (R : Roster) : R.J →* R.JAll where
  toFun j _ := j
  map_one' := rfl
  map_mul' _ _ := rfl

def Setting.wtRep {R : Roster} (D : Setting R) :
    R.J →* Module.End ℂ D.plaques.weights :=
  D.plaques.rep.comp R.wtDiag

/--
Measure a marked class.

* `A` fixes geometry and label system, `d` the horizontal prices.
* `i` is the slot (the laws are for single-slot rosters).
* `j` is total measurement degree (Euler derivative degree).
* Extra auxiliary powers `e` refer to the auxiliary projective
  hyperplane classes. With no aux inputs take `e=0`.
* `μ` reads finite measurements.
* Input marked homology at the diagonal weight representation;
  intended on the homological grade
      bare word dimension + sum of powers − j.
-/
class WTProgram (R : Roster) [BM (Space R.k)] where
  run {S : Shape R} (A : Ordnance S) {σ : Type} [Finite σ] (d : Dial S σ)
    (i : R.I) (j : ℕ) (e : (S.profile i).Aux → ℕ)
    (μ : (A.alcove d).Stamp) :
    MarkCH A.D.wtRep (S.profile i).word →ₗ[ℂ] ℂ

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
