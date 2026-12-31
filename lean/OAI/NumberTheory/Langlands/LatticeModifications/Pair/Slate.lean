module

public import OAI.NumberTheory.Langlands.AF.Scales

/-!
# Rank amalgamation (scalar)

One can amalgamate measured abelians given common arrow diagrams
of equal rank data. A tool for accepting accelerated comparisons
involving just rank data. No tensor coefficients action assumed or returned!
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

class Slate : Prop where
  amalg {C A B : Ac.{0}} [Abel A] [Measured A] [Abel B] [Measured B]
    (F : AF C A) (G : AF C B)
    (eqrk : ∀ {X Y} (f : Mor X Y), (len A).rk (F.map f) = (len B).rk (G.map f)) :
    ∃ (D : Ac.{0}) (_ : Abel D) (_ : Measured D) (L : AF A D) (R : AF B D),
      L.Scales 1 ∧ R.Scales 1 ∧ Nonempty (AI (F.seq L) (G.seq R))

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
