module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MeterForm

/-!
# Representing rational wires in arithmetic

This weaker version of Engine is used to read meters through horizontal
arithmetic: the rational wire arrows are represented but not necessarily
the full ambient wire arrows.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires

open ArithmeticIntersections
open scoped Ac

variable {k : Type} [Field k] {G : Ground} {A : Arena G}

/-- Representation data. The map `take` need only be correct on rational arrows. -/
structure Boiler (W : Wires A k) (R : Arith) where
  bundle : W.C → R.Bundle
  scalar : k →+* R.k
  take {X Y : W.C} : Mor X Y → Mor (bundle X).gen (bundle Y).gen

namespace Boiler

variable {W : Wires A k} {R : Arith} (b : W.Boiler R)

structure Valid : Prop where
  aid (X) : b.take (aid X) = aid _
  seq {X Y Z} {f : Mor X Y} {g : Mor Y Z} : W.score.rat f → W.score.rat g →
    b.take (f ≫ₐ g) = b.take f ≫ₐ b.take g
  add {X Y} {f g : Mor X Y} : W.score.rat f → W.score.rat g →
    b.take (f + g) = b.take f + b.take g
  scalar (a X) : b.take (W.scalar a X) = R.genericScalar b.scalar a _
  rank (X) : R.rank (b.bundle X).gen = W.size X
  pole {X Y} {f : Mor X Y} : W.score.rat f →
    (b.bundle X).form.pole (b.bundle Y).form (b.take f) = ENNReal.ofReal (W.score.height f)

def Tensorial : Prop :=
  ∀ X Y, ∃ i : IsoA ((b.bundle X).gen ⊗ₒ (b.bundle Y).gen) (b.bundle (X ⊗ₒ Y)).gen,
    ((b.bundle X).form.tensor (b.bundle Y).form).reframe i = (b.bundle (X ⊗ₒ Y)).form ∧
    ∀ {f : Mor X X} {g : Mor Y Y}, W.score.rat f → W.score.rat g →
      (b.take f ⊗ₐ b.take g) ≫ₐ i.hom = i.hom ≫ₐ b.take (f ⊗ₐ g)

end Boiler
end OAI.NumberTheory.Langlands.FundamentalCurve.Wires
