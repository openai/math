module

public import OAI.NumberTheory.Langlands.Row.RowIso
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
public import OAI.NumberTheory.Langlands.TensorTransformations

/-!
# Row functors

Additive tensor functors compatible with grades and dimensions.
See `LMSPull` for pullback of a local metric system along a row functor.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

/-- Row functor, with grade map defined on all grades. -/
structure RowFun (C D : Ac) [Tensor C] [Rows C] [Tensor D] [Rows D] extends TFun C D where
  grade : Rows.Grade C →* Rows.Grade D
  active (A : Row C) : Rows.Active (grade A.grade) (obj A.obj)
  dim (A : Row C) : Rows.dim (grade A.grade) (obj A.obj) = A.dim

namespace RowFun

variable {C D E : Ac} [Tensor C] [Rows C] [Tensor D] [Rows D] [Tensor E] [Rows E]
  (F : RowFun C D) {A B : Row C}

instance : Coe (RowFun C D) (TFun C D) := ⟨toTFun⟩
instance : CoeFun (RowFun C D) (fun _ => C → D) := ⟨fun F => F.obj⟩

@[instance_reducible] def row (A : Row C) : Row D :=
  ⟨F A.obj, F.grade A.grade, F.active A⟩

theorem row_obj (A : Row C) : (F.row A).obj = F A.obj := rfl

@[simp] theorem row_grade (A : Row C) : (F.row A).grade = F.grade A.grade := rfl

@[simp] theorem row_dim (A : Row C) : (F.row A).dim = A.dim := F.dim A

theorem same (h : A.Same B) : (F.row A).Same (F.row B) :=
  congrArg F.grade h.grade_eq

def rowIso (e : A.Iso B) : (F.row A).Iso (F.row B) :=
  ⟨F.iso e.toIsoA, F.same e.same⟩

def sumIso (h : A.Same B) : (F.same h).sum.Iso (F.row h.sum) :=
  ⟨(F.bipIso A.obj B.obj).symm, .rfl⟩

def mulIso (A B : Row C) : (F.row A * F.row B).Iso (F.row (A * B)) :=
  ⟨F.mul .., by simp [Row.Same]⟩

def unitIso : Row.Iso 1 (F.row 1) :=
  ⟨F.unit, by simp [Row.Same]⟩

theorem rowIso_iso (e : A.Iso B) : (F.rowIso e).toIsoA = F.iso e.toIsoA := rfl

theorem sumIso_iso (h : A.Same B) :
    (F.sumIso h).toIsoA = (F.bipIso A.obj B.obj).symm := rfl

theorem mulIso_iso (A B : Row C) :
    (F.mulIso A B).toIsoA = F.mul A.obj B.obj := rfl

theorem unitIso_iso : F.unitIso.toIsoA = F.unit := rfl

@[simp] theorem rowIso_refl (A : Row C) : F.rowIso (.refl A) = .refl _ :=
  Row.Iso.ext (F.map_aid A.obj)

@[simp] theorem rowIso_symm (e : A.Iso B) : F.rowIso e.symm = (F.rowIso e).symm := rfl

@[simp] theorem rowIso_trans {W : Row C} (e : A.Iso B) (f : B.Iso W) :
    F.rowIso (e.trans f) = (F.rowIso e).trans (F.rowIso f) :=
  Row.Iso.ext (F.map_seq e.hom f.hom)

/-- Identity row functor. -/
@[instance_reducible] def id (C : Ac) [Tensor C] [Rows C] : RowFun C C where
  toTFun := TFun.id C
  grade := MonoidHom.id _
  active A := A.active
  dim _ := rfl

@[simp] theorem id_toTFun : (id C).toTFun = TFun.id C := rfl
theorem id_row (A : Row C) : (id C).row A = A := rfl
theorem id_rowIso (e : A.Iso B) : (id C).rowIso e = e := rfl
theorem id_mulIso (A B : Row C) : (id C).mulIso A B = Row.Iso.refl (A * B) := rfl
theorem id_unitIso : (id C).unitIso = Row.Iso.refl (1 : Row C) := rfl

theorem id_sumIso (h : A.Same B) : (id C).sumIso h = Row.Iso.refl h.sum := by
  apply Row.Iso.ext
  change ((AF.id C).bipIso A.obj B.obj).inv = aid (bip A.obj B.obj)
  apply bip.ext_out <;> erw [Mor.seq_aid]
  · exact AF.bipIso_inl_inv (AF.id C) ..
  · exact AF.bipIso_inr_inv (AF.id C) ..

variable (G : RowFun D E)

/-- Compose row functors in diagrammatic order. -/
@[instance_reducible] def seq : RowFun C E where
  toTFun := F.toTFun.seq G.toTFun
  grade := G.grade.comp F.grade
  active A := G.active (F.row A)
  dim A := (G.dim (F.row A)).trans (F.row_dim A)

@[simp] theorem seq_toTFun : (F.seq G).toTFun = F.toTFun.seq G.toTFun := rfl
theorem seq_row (A : Row C) : (F.seq G).row A = G.row (F.row A) := rfl
theorem seq_rowIso (e : A.Iso B) :
    (F.seq G).rowIso e = G.rowIso (F.rowIso e) := rfl
theorem seq_mulIso (A B : Row C) :
    (F.seq G).mulIso A B =
      (G.mulIso (F.row A) (F.row B)).trans (G.rowIso (F.mulIso A B)) := rfl
theorem seq_unitIso : (F.seq G).unitIso = G.unitIso.trans (G.rowIso F.unitIso) := rfl

theorem seq_sumIso (h : A.Same B) :
    (F.seq G).sumIso h = (G.sumIso (F.same h)).trans (G.rowIso (F.sumIso h)) := by
  apply Row.Iso.ext
  change ((F.toAF.seq G.toAF).bipIso A.obj B.obj).inv =
    (G.bipIso ..).inv ≫ₐ G.map (F.bipIso A.obj B.obj).inv
  apply bip.ext_out
  · erw [G.bipIso_inl_inv_seq, AF.bipIso_inl_inv, ← G.map_seq, AF.bipIso_inl_inv]
    rfl
  · erw [G.bipIso_inr_inv_seq, AF.bipIso_inr_inv, ← G.map_seq, AF.bipIso_inr_inv]
    rfl

variable (F' : RowFun C D) (t : TI F.toTFun F'.toTFun) (h : F.grade = F'.grade)

/-- Bridge induced by monoidal natural isomorphism. -/
def bridge (A : Row C) : (F.row A).Iso (F'.row A) :=
  ⟨t.app A.obj, by simp [Row.Same, h]⟩

theorem bridge_iso (A : Row C) : (F.bridge F' t h A).toIsoA = t.app A.obj := rfl

theorem rowIso_bridge (e : A.Iso B) :
    (F.rowIso e).trans (F.bridge F' t h B) =
      (F.bridge F' t h A).trans (F'.rowIso e) :=
  Row.Iso.ext (t.natural e.hom)

theorem unitIso_bridge :
    F.unitIso.trans (F.bridge F' t h 1) = F'.unitIso :=
  Row.Iso.ext t.unit

theorem mulIso_bridge (A B : Row C) :
    (F.mulIso A B).trans (F.bridge F' t h (A * B)) =
      ((F.bridge F' t h A).mul (F.bridge F' t h B)).trans (F'.mulIso A B) :=
  Row.Iso.ext (t.mul A.obj B.obj)

theorem sumIso_bridge (s : A.Same B) :
    (F.sumIso s).trans (F.bridge F' t h s.sum) =
      ((F.bridge F' t h A).sum (F.bridge F' t h B) (F.same s)).trans (F'.sumIso s) := by
  apply Row.Iso.ext
  change (F.bipIso A.obj B.obj).inv ≫ₐ (t.app (bip A.obj B.obj)).hom =
    bip.map (t.app A.obj).hom (t.app B.obj).hom ≫ₐ (F'.bipIso ..).inv
  apply bip.ext_out <;> simp [t.natural]

end RowFun
end OAI.NumberTheory.Langlands
