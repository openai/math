module

public import OAI.NumberTheory.Langlands.AdditiveTensorCategories

/-! # Transformations and isomorphisms of tensor functors -/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C D : Ac}

section

variable [SemTensor C] [SemTensor D]

structure STT (F G : STFun C D) extends AT F.toAF G.toAF where
  mul (X Y : C) :
    (F.mul X Y).hom ≫ₐ app (X ⊗ₒ Y) =
      app X ⊗ₐ app Y ≫ₐ (G.mul X Y).hom

structure STI (F G : STFun C D) extends AI F.toAF G.toAF where
  mul (X Y : C) :
    (F.mul X Y).hom ≫ₐ (app (X ⊗ₒ Y)).hom =
      (app X).hom ⊗ₐ (app Y).hom ≫ₐ (G.mul X Y).hom

end

variable [Tensor C] [Tensor D]

structure TT (F G : TFun C D) extends STT F.toSTFun G.toSTFun where
  unit : F.unit.hom ≫ₐ app (tUnit C) = G.unit.hom

structure TI (F G : TFun C D) extends STI F.toSTFun G.toSTFun where
  unit : F.unit.hom ≫ₐ (app (tUnit C)).hom = G.unit.hom

end OAI.NumberTheory.Langlands
