module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Rod
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Perspective

/-!
# Viewing the display and its Euler readings
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory DG Supply PIT Emission Pair.Illum
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

namespace Pair.Illum

variable {I : Type} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {U : UFrame I} {F : Face} {m : f.records I}
variable {O : Objective (f.years I) U F m}

/-- The contribution at a packet. At unit rank simply the Euler
polynomial evaluated at packet label. -/
abbrev Objective.credit (O : Objective (f.years I) U F m)
    (p : O.Token) (X : O.C) : ℂ :=
  O.wt p * MvPolynomial.eval (Lab.rc (Lab.qr (O.label p))) (O.venue.P.χ X)

structure Focus.Vista (g : Focus O) (d : ℕ) : Prop where
  valued : O.fol.studio.Valued O.L O.c g.gauge.ink d
  finite (p) (X) : Set.Finite { j | ¬ IsZeroA (obs (g.Γ p) X j) }
  euler (p) (X) : O.credit p X = (g.euler p X : ℂ)
  live (x p) : O.fol.roll.live x p →
    O.credit p (O.gen.obj x) = (len _ (g.Γ p (O.gen.obj x)) : ℂ)
  line (r : O.ι → ℚ) : ∃ p : O.Token, O.label p = r ∧ O.wt p = 1

end Pair.Illum
end OAI.NumberTheory.Langlands.LatticeModifications
