module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Test
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Glare
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Pose.Fiber
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Pane

/-!
# Enamel of fiber bills from poses matching line prices
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Pose

open AG Space _root_.CategoryTheory Set

variable {R : Roster} {S : Shape R} {c : S.Center}
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]

variable {L : SlotLevel c.profile.word} {X : Space R.k} (P : Pose c L X)
variable (p : c.TintPoly) (e : c.Garnish)

abbrev sugar := A.pull (P.traffic ≫ Space.prod.snd) (S.trimPower c.i e)

abbrev ice (j) := A.pull P.traffic (S.enamelPrice j)

def Ice (M : S.Panel → ELine (GD.discrete X)) : Prop :=
  ∀ j, c1 (M j).val = P.ice j

lemma ice_lining : c.lining P.ice = c.hues P.traffic := by
  funext i
  rw [lining,hues,ice,enamelPrice]
  split <;> simp [A.pull_comp, landing]

lemma ice_tensor :
    MvPolynomial.aeval P.ice (c.tensor p e) = P.color p * P.sugar e := by
  rw [tensor_eval, ice_lining, sugar, trimPower]
  congr 1
  simp only [ice, enamelPrice, A.pull_comp, map_prod, map_pow]

open Mint.Node

lemma enamel_tensor {M} (m : P.Ice M) :
    enamel M (c.tensor p e) = P.color p * P.sugar e := by
  rw [enamel, funext m, ice_tensor]

lemma enamel_cape {M} (m : P.Ice M) :
    enamel M ((c.cape p e).normal MvPolynomial.X 0) =
      P.sugar e * (c.a.normal (c.hues P.traffic) 0 * P.color p) := by
  rw [enamel, funext m, cape_eval, ice_tensor, ice_lining]
  ring

lemma enamel_fringe (b : EStamp (GD.discrete X))
    {M} (m : P.Ice (M ∘ some))
    (n : c1 (M none).val = c1 b.L.val) :
    enamel M (c.fringeDefect p e) =
      P.sugar e * (P.color p * c.nick P.traffic b) := by
  have price : (fun i => c1 (M i).val) ∘ some = P.ice := funext m
  rw [enamel, fringe_eval, n, price, ice_lining, ice_tensor, nick]
  ring

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Pose
