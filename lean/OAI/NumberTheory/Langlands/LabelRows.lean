module

public import OAI.NumberTheory.Langlands.LMSRows
public import OAI.NumberTheory.Langlands.LabelCat.LabelCatBasic
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.ULift

/-!
# Rows of the labelled category

For `(L : LabelCat C G) [L.Law]`, we equip `L.cat` with rows. Its grades are pairs
of source grades and label classes. For `A : Row L.cat`:

* `A.lBase : Row C`
* `A.lLab : G`
* `A.pure : L.Pure A.obj`

Use the usual LabelCat API for arrows, e.g. `L.single A.pure B.pure g f`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands
open scoped Ac
open SG

universe u v w
variable {C : Ac.{u}} [Tensor C] [Rows C] {G : SG.{v,w}} (L : LabelCat C G) [L.Law]

instance : Rows L.cat where
  Grade := Rows.Grade C × ULift.{w} G.Pi0
  Active g X := L.Pure X ∧ Rows.Active g.1 (L.base X) ∧ cl (L.lab X) = g.2.down
  active_one := ⟨L.pure_unit, Rows.active_one, rfl⟩
  active_mul h k := ⟨h.1.mul k.1, Rows.active_mul h.2.1 k.2.1,
    congrArg₂ (· * ·) h.2.2 k.2.2⟩
  active_sum h k := ⟨h.1.sum k.1 (h.2.2.trans k.2.2.symm), Rows.active_sum h.2.1 k.2.1, h.2.2⟩
  dim g X := Rows.dim g.1 (L.base X)
  dim_pos h := Rows.dim_pos h.2.1
  dim_one := Rows.dim_one
  dim_mul h k := Rows.dim_mul h.2.1 k.2.1
  dim_sum h k := Rows.dim_sum h.2.1 k.2.1
  dim_iso h k e := Rows.dim_iso h.2.1 k.2.1 (L.augIso h.1 k.1 e)

@[instance_reducible]
def LabelCat.rMk (A : Row C) (s : G) : Row L.cat :=
  ⟨L.atom A.obj s, ⟨A.grade, ⟨cl s⟩⟩, L.pure_atom .., A.active, rfl⟩

namespace Row
variable {L}

@[instance_reducible] def lBase (A : Row L.cat) : Row C :=
  ⟨L.base A.obj, A.grade.1, A.active.2.1⟩

@[instance_reducible] def lLab (A : Row L.cat) : G := L.lab A.obj

theorem pure (A : Row L.cat) : L.Pure A.obj := A.active.1

theorem cl_lLab (A : Row L.cat) : cl A.lLab = A.grade.2.down := A.active.2.2

theorem dim_lBase (A : Row L.cat) : A.lBase.dim = A.dim := rfl

variable {A B : Row L.cat}

theorem Same.lBase (h : A.Same B) : A.lBase.Same B.lBase :=
  congrArg (fun g : Rows.Grade L.cat => g.1) h.grade_eq

theorem Same.lLab (h : A.Same B) : cl A.lLab = cl B.lLab := by
  rw [cl_lLab, cl_lLab, h.grade_eq]

theorem label_same_iff :
    A.Same B ↔ A.lBase.Same B.lBase ∧ cl A.lLab = cl B.lLab := by
  refine ⟨fun h => ⟨h.lBase, h.lLab⟩, ?_⟩
  rintro ⟨h, k⟩
  rw [cl_lLab, cl_lLab] at k
  exact Prod.ext h.grade_eq (congrArg ULift.up k)

def Iso.lBase (i : Iso A B) : Iso A.lBase B.lBase :=
  ⟨L.augIso A.pure B.pure i.toIsoA, i.same.lBase⟩

def lIso (A B : Row L.cat) (g : GA A.lLab B.lLab) (i : Iso A.lBase B.lBase) : Iso A B :=
  ⟨L.singleIso A.pure B.pure g i.toIsoA, label_same_iff.mpr ⟨i.same, g.cl_eq⟩⟩

theorem lBase_one : (1 : Row L.cat).lBase = 1 := rfl
theorem lLab_one : (1 : Row L.cat).lLab = G.one := rfl
theorem lBase_mul : (A * B).lBase = A.lBase * B.lBase := rfl
theorem lLab_mul : (A * B).lLab = A.lLab ⋄₉ B.lLab := rfl
theorem lBase_sum (h : A.Same B) : h.sum.lBase = h.lBase.sum := rfl
theorem lLab_sum (h : A.Same B) : h.sum.lLab = A.lLab := rfl

end Row

namespace LabelCat

theorem lBase_rMk (A : Row C) (s : G) : (L.rMk A s).lBase = A := rfl
theorem lLab_rMk (A : Row C) (s : G) : (L.rMk A s).lLab = s := rfl
@[simp] theorem dim_rMk (A : Row C) (s : G) : (L.rMk A s).dim = A.dim := rfl

end LabelCat
end OAI.NumberTheory.Langlands
