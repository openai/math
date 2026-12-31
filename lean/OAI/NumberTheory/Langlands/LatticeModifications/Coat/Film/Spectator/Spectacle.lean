module

public import OAI.NumberTheory.Langlands.LatticeModifications.Socket.Spectator
public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Film
public import OAI.NumberTheory.Langlands.AF.Scales

/-!
# A spectator for a specialization film

One right tensor operation, specialized as an exact endofunctor on
the film heart with length scaling. Requires compatibility with cut
specialization in addition to the square for good arrows.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coat.Film

open scoped Ac

variable {B : Bench} {s : Socket B} {d : Medium B.A} {D : Heart}

structure Spectator (v : Film s.eye d D) (Z : B.N) where
  F : AF D.C D.C
  scales : F.Scales (B.rank Z)
  iso X : IsoA (F (v.v X)) (v.v (X ⊗ₒ Z))
  natural {X Y} {a : B.Arr X Y} : d.ok a →
    F.map (v.sp a) ≫ₐ (iso Y).hom =
      (iso X).hom ≫ₐ v.sp (B.A.wr a Z)
  wash {X} (p : Sb (s.eye.eval X)) :
    v.wash _ (s.rcyl Z p) =
      (iso X).hom.push (F.sub (v.wash X p))

end OAI.NumberTheory.Langlands.LatticeModifications.Coat.Film
