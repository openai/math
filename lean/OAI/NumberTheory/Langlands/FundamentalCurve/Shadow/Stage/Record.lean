module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Record.Basic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Subst

/-! Interface to affine chart diagrams of records. -/

@[expose] public section

open CategoryTheory
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage

variable {W k : Type} [CommRing k] {P : Pool W}
variable {M N L : Type} {m : M → Model k P} {n : N → Model k P} {l : L → Model k P}

/-- The affine chart of a shadow with row actions. -/
@[instance_reducible] def recordChart (B : Stage m) : Record.Chart P.κ (CommAlgCat.{0} k)ᵒᵖ where
  Row := P.I
  Token := Token m
  label := B.color
  aleph0_le := Cardinal.aleph0_le_continuum.trans P.large.le
  row_le := P.size
  fiber_eq := B.full
  obj := Opposite.op (CommAlgCat.of k B.Chart)
  act p := (CommAlgCat.ofHom (B.rowMap p)).op
  act_refl := by
    apply Quiver.Hom.unop_inj
    ext x : 2
    exact B.rowMap_one x
  act_thenPlace p q := by
    apply Quiver.Hom.unop_inj
    ext x : 2
    exact B.rowMap_mul p q x

variable {B : Stage m} {C : Stage n} {D : Stage l}

/-- The record map of a substitution. -/
def Subst.recordMap (f : B.Subst C) : Record.Chart.Map B.recordChart C.recordChart where
  token := f.pull
  run p := (CommAlgCat.ofHom (f.map p)).op
  run_pre r p := by
    apply Quiver.Hom.unop_inj
    ext x : 2
    exact (Subst.refl B).map_thenRecord f r p x
  run_post p r := by
    apply Quiver.Hom.unop_inj
    ext x : 2
    exact f.map_thenRecord (Subst.refl C) p r x

theorem recordMap_refl (B : Stage m) :
    (Subst.refl B).recordMap = B.recordChart.refl := rfl

theorem recordMap_comp (f : B.Subst C) (g : C.Subst D) :
    Record.Chart.Comp f.recordMap g.recordMap (f.trans g).recordMap where
  token := rfl
  run p q := by
    apply Quiver.Hom.unop_inj
    ext x : 2
    exact f.map_thenRecord g p q x

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage
