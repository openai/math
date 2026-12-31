module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.PackTree
public import OAI.NumberTheory.Langlands.GradeTensor

/-!
# Grading on columns and trees
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open CategoryTheory.Langlands

open scoped Ac

variable {ι : Type}
namespace Tree

@[instance_reducible]
def choice (w : Tree) (ι : Type) : Type :=
  match w with
  | .leaf => ι
  | .pair u v => u.choice ι ×ₗ v.choice ι

instance fin [Fintype ι] : (w : Tree) → Fintype (w.choice ι)
  | .leaf => inferInstanceAs (Fintype ι)
  | .pair u v =>
    letI := fin u
    letI := fin v
    inferInstanceAs (Fintype (_ ×ₗ _))

instance ord [LinearOrder ι] : (w : Tree) → LinearOrder (w.choice ι) :=
  Tree.rec (motive := fun w => LinearOrder (w.choice ι))
    (inferInstanceAs (LinearOrder ι))
    (fun u v _ _ => inferInstanceAs (LinearOrder (u.choice ι ×ₗ v.choice ι)))

def axis : (w : Tree) → w.choice ι → w.pos → ι
  | .leaf, i => fun _ => i
  | .pair u v, i => Sum.elim (u.axis (ofLex i).1) (v.axis (ofLex i).2)

end Tree

variable {C : Ac} [Abel C] [Fintype ι] [LinearOrder ι] {X Y : C}

def Tree.grade [Tensor C] [TensorExact C] :
    (w : Tree) → Grading X Y ι → Grading (w.eval X) (w.eval Y) (w.choice ι)
  | .leaf, g => g
  | .pair u v, g => (Tree.grade u g).tensor (Tree.grade v g)

namespace Col

lemma sbZero (u v : Sb (0 : C)) : u = v := by
  ext x
  rw [Subsingleton.elim x 0]
  simp

def gradeZero : Grading (0 : C) 0 ι where
  split := {
    proj := fun _ => 0
    proj_univ := ((IsZeroA.zero C).eq_from _).symm
    proj_empty := rfl
    proj_seq := fun _ _ => (IsZeroA.zero C).eq_from _
    proj_add_compl := fun _ => Eq.trans ((IsZeroA.zero C).eq_from _)
      ((IsZeroA.zero C).eq_from _).symm
  }
  cut _ := .refl _
  range _ := sbZero _ _
  mulVal _ := sbZero _ _
  ker _ := sbZero _ _
  total := sbZero _ _

def grade : (c : Col) → Grading X Y ι → Grading (c.eval X) (c.eval Y) ι
  | .zero, _ => gradeZero
  | .one, g => g
  | .plus c d, g => (c.grade g).prod (d.grade g)

lemma cut_grade (c : Col) (g : Grading X Y ι) (i) (x) (y) :
    (c.grade g).cut i x y ↔ ∀ j, g.cut i ((c.pack X).proj j x) ((c.pack Y).proj j y) := by
  induction c with
  | zero =>
    change (RelA.refl (0 : C)) x y ↔ ∀ j : Empty, _
    rw [RelA.refl_rel]
    exact iff_of_true (Subsingleton.elim (α := El (0 : C)) x y) (fun j => Empty.elim j)
  | one =>
    change g.cut i x y ↔ ∀ _ : Unit, g.cut i (aid X x) (aid Y y)
    simp
  | plus c d ih jh =>
    rw [grade, Grading.cut_prod, RelA.prod_rel, ih, jh]
    simp [pos, pack, Pack.plus]

end Col
end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
