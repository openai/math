module

public import OAI.NumberTheory.Langlands.SGBasic

/-! # Binary monoidal identification -/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped SG

variable {G H I : SG}

namespace GA

def rotate (X Y Z : G) : GA (X ⋄₉ Y ⋄₉ Z) (Y ⋄₉ X ⋄₉ Z) :=
  (assoc ..).inv ≫₉ braid X Y ⊗₉ id Z ≫₉ assoc ..

def mix4 (X Y Z W : G) : GA ((X ⋄₉ Y) ⋄₉ Z ⋄₉ W) ((X ⋄₉ Z) ⋄₉ Y ⋄₉ W) :=
  assoc _ _ _ ≫₉ id X ⊗₉ rotate Y Z W ≫₉ (assoc ..).inv

end GA

/-- Monoidal natural identification of functors `F ⊗ E` and `D`. -/
structure SGBin (F E D : SGFun G H) where
  app (X) : GA (F X ⋄₉ E X) (D X)
  natural {X Y} (g : GA X Y) : F.map g ⊗₉ E.map g ≫₉ app _ = app _ ≫₉ D.map g
  mul (X Y) : F.mul X Y ⊗₉ E.mul X Y ≫₉ app _ =
    GA.mix4 _ _ _ _ ≫₉ app X ⊗₉ app Y ≫₉ D.mul X Y
  unit : F.unit ⊗₉ E.unit ≫₉ app _ = GA.lUnit _ ≫₉ D.unit

namespace SGBin

variable {F E D : SGFun G H}

def pre (p : SGBin F E D) (L : SGFun I G) :
    SGBin (L.seq F) (L.seq E) (L.seq D) where
  app X := p.app (L X)
  natural g := p.natural (L.map g)
  mul X Y := by
    simp only [SGFun.seq_obj, SGFun.seq_mul, GA.tensor_seq, GA.seq_assoc]
    rw [p.natural, ra₉% p.mul]
  unit := by
    simp only [SGFun.seq_unit, GA.tensor_seq, GA.seq_assoc]
    rw [p.natural, ra₉% p.unit]

end SGBin
end OAI.NumberTheory.Langlands
