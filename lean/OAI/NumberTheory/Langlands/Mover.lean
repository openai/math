module

public import OAI.NumberTheory.Langlands.AF.Wire
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionBasic
public import OAI.NumberTheory.Langlands.AF.AFDefs

/-!
# Moving out right wire spectators

For additive maps between two arithmetics with a common wire system.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.TFun

open scoped Ac

variable {R : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith} {W : Ac} [Tensor W]
variable (F : TFun W R.B)

/-- Gather two wire spectators on the right. Coherent-side isomorphism. -/
def gather (X : R.C) (P Q : W) :
    IsoA ((X ⊗ₒ R.obj (F P)) ⊗ₒ R.obj (F Q)) (X ⊗ₒ R.obj (F (P ⊗ₒ Q))) :=
  (tAssoc ..).trans ((IsoA.refl X).tensor (R.obj.iso (F.mul P Q)))

/-- Drop unit wire spectator. -/
def dropWire (X : R.C) : IsoA (X ⊗ₒ R.obj (F (tUnit W))) X :=
  ((IsoA.refl X).tensor (R.obj.iso F.unit.symm)).trans (tRUnit X)

end OAI.NumberTheory.Langlands.TFun

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap

open scoped Ac

variable {R S : Arith}
variable {W : Ac} [Tensor W]

/-- Comparison for tensoring by wires on the right. -/
structure Mover (m : AddMap R S) (F : TFun W R.B) (G : TFun W S.B) where
  app (X : R.C) (P : W) : Mor (m.c (X ⊗ₒ R.obj (F P)))
    (m.c X ⊗ₒ S.obj (G P))

namespace Mover

variable {m : AddMap R S} {F : TFun W R.B} {G : TFun W S.B}
variable (M : m.Mover F G)

/-- The comparison is a natural isomorphism. -/
structure Valid : Prop where
  iso (X P) : (M.app X P).IsIso
  natural {X Y P Q} (f : Mor X Y) (g : Mor P Q) :
    m.c.map (f ⊗ₐ R.obj.map (F.map g)) ≫ₐ M.app Y Q =
      M.app X P ≫ₐ m.c.map f ⊗ₐ S.obj.map (G.map g)

/-- Right action coherence. -/
structure Coh : Prop extends M.Valid where
  assoc (X P Q) :
    m.c.map (F.gather X P Q).hom ≫ₐ M.app X (P ⊗ₒ Q) =
      M.app _ Q ≫ₐ M.app X P ▷ₐ _ ≫ₐ (G.gather (m.c X) P Q).hom
  unit (X) : m.c.map (F.dropWire X).hom =
    M.app X (tUnit W) ≫ₐ (G.dropWire (m.c X)).hom

/-- Comparison on the generic fiber of a bundle. -/
def gen (A : R.Bundle) (P : W) :
    Mor (m.bundle (A.tensor (F.bundle P))).gen ((m.bundle A).tensor (G.bundle P)).gen :=
  (m.bundle (A.tensor (F.bundle P))).map ((m.bundle A).tensor (G.bundle P)) (M.app _ _)

/-- Transport a bundle relation with spectators. -/
def rotate (A B : R.Bundle) (P Q : W)
    (r : RelA (A.tensor (F.bundle P)).gen (B.tensor (F.bundle Q)).gen) :
    RelA ((m.bundle A).tensor (G.bundle P)).gen ((m.bundle B).tensor (G.bundle Q)).gen :=
  (M.gen A P).asRel.flip ≫ᵣ m.g.relMap r ≫ᵣ (M.gen B Q).asRel

end Mover
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap
