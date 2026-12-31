module

public import OAI.NumberTheory.Langlands.Probe.Tower
public import OAI.NumberTheory.Langlands.Price.CompareDefs
public import OAI.NumberTheory.Langlands.CompleteDef

/-!
# Price on the inverse limit

Given complete prices on levels, with compatible charges and
sufficiently small phase error for transition functors,
there is a price on a Milnor inverse limit, compatible up
to small error. This statement does not include completeness
of the resulting price, which can be achieved separately
in enhanced applications.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe

open CategoryTheory Limits TriCat

/-- Data of converging prices on fixed tower. -/
structure Steps {C : TriCat.{0}} (T : Tower C) where
  P (i : ℕ) : Price (T.D i)
  complete (i : ℕ) : (P i).Complete
  charge (i : ℕ) (X : T.D (i+1)) : (P i).Z ((T.f i).obj X) = (P (i+1)).Z X
  ε : ℕ → ℝ
  pos (i : ℕ) : 0 < ε i
  small (i : ℕ) : ε i < 1/10
  step (i : ℕ) : ε (i+1) = ε i / 2
  strict (i : ℕ) : (P (i+1)).Strict (P i) (T.f i) (ε i / 4)

/-- Statement of the limiting construction. -/
def TowerAPI : Prop :=
  ∀ {C : TriCat.{0}} (T : Tower C) (_ : T.Milnor) (s : Steps T),
    ∃ P : Price C, (∀ i (X : C), (s.P i).Z (T.atObj i X) = P.Z X) ∧
      ∀ i, P.Strict (s.P i) (T.r i) (s.ε i)

end OAI.NumberTheory.Langlands.Probe
