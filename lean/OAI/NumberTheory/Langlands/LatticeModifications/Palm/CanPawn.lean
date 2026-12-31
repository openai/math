module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn

/-!
# Raw-width tester capability for escalating fees
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm

open Supply Emission PIT Wall Teller XP

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
  (t : Narrow x) (a : ℚ)

/-- Auxiliary choices upgrading a series of posted yaw fees to a pawn. -/
structure Prep (x : Years K T) (p : x.Wide) where
  s : ∀ i, (p i).Shade (x i).lamp
  J : UFrame ℕ
  A : ℚ
  ε : ℕ → ℚ
  N : ℕ → ℕ+

variable {R : Roster} {S : Wall.Shape R}
  {G : Type*} {Q : G → Counter S F}
  (D : ∀ X, Deposit (m.station U F) (x.wide p m) (Q X))
  (w : Prep x p)

abbrev Prep.pawn (X : ℕ+ → G) (v : ∀ d, (Q (X d)).E) : Pawn x U F m p where
  t := t
  s := w.s
  J := w.J
  a := a
  A := w.A
  ε := w.ε
  R _ := R
  S _ := S
  Q j := Q (X (w.N j))
  D j := D (X (w.N j))
  v j := (v (w.N j)).val

def Prep.Window (X : ℕ+ → G) : Prop :=
  ∀ j, (D (X (w.N j))).q.W ≤ ((w.ε j : ℝ) * w.N j) * (D (X (w.N j))).price.depth


/-- For any admissible depth-indexed choice of a rig (place to measure)
and a vertical fee on it, some pullback fits all pawn requirements.
Given a display of the *same* wage by scripts on those rigs,
with formulas on the chosen fee or on its complement (depending
on mode), the pawn lets us obtain Score for it. -/
def CanPawn (b : x.Buttons) (n : ℕ → ℕ) (adm : ℕ+ → ∀ X, (Q X).E → Prop) : Prop :=
  ∀ (X : ℕ+ → G) (v : ∀ d, (Q (X d)).E),
    (∀ d, adm d (X d) (v d)) →
    ∃ w : Prep x p, (w.pawn t a D X v).Fits b n ∧ w.Window D X

end OAI.NumberTheory.Langlands.LatticeModifications.Palm
