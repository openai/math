module

public import OAI.NumberTheory.Langlands.AG.LinePic
public import OAI.NumberTheory.Langlands.AG.Chern

/-!
# Additive first Chern on Pic, helper for Palaces
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rialto
open AG CategoryTheory
variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]

variable [ChernAPI k] {X Y : Space k}

def sheen : Pic X →+ A X := by
  let f : Pic X → A X := Pic.lift c1 (fun _ _ => c1_iso)
  have add (x y : Pic X) : f (x + y) = f x + f y := by
    induction x; induction y; exact c1_mul ..
  exact { toFun := f, map_zero' := by simpa using (add 0 0).symm, map_add' := add }

lemma sheen_cls (L : QC.Line X) : sheen L.cls = c1 L := rfl

lemma sheen_pull (f : Y ⟶ X) (x : Pic X) :
    sheen (Pic.pull f x) = A.pull f (sheen x) := by
  induction x; exact c1_pull ..

lemma sheen_degree (x : Pic X) : (sheen x).HasDegree 1 := by
  induction x; exact c1_degree _

end OAI.NumberTheory.Langlands.LatticeModifications.Rialto
