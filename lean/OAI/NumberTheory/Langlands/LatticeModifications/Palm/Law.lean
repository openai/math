module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Legacy
public import OAI.NumberTheory.Langlands.LatticeModifications.BP.Score
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Writer

/-!
# Score at a Pawn
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm

open _root_.CategoryTheory DG PIT Supply Emission Wall Teller Lab

variable [Serre.Available.{0}]
  {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}

  {b : x.Buttons} {n : ℕ → ℕ}
  (P : Pawn x U F m p)

/-- Score from a differential symbol on yaw labels. -/
abbrev grading {κ : Type} (exact : Prop) (g : MvPolynomial κ ℂ) : BP.Spec κ :=
  ⟨exact, Venue.symbol g⟩

namespace Pawn
variable (i : ℕ)

/-- Instructions at a single year. Positive and negative marks are
complementary. In exact mode their sum, multiplied by the staggering
step size, costs at least a full scalar window. -/
structure Card (mode : Seal.Mode) (wage : ((x.scene U F m).sec mode).C.Obj → ℂ)
    (light : ℕ) (exact : Prop) (g : MvPolynomial (Option F) ℂ) (k : ℝ) where
  script : (P.Q i).dir.desk.Script
  pays : (P.D i).passbook.issue mode script = wage
  cost : ∃ t r, (P.Q i).dir.Cheap script t r
    ((P.Q i).dir.old.vec F.cone.unit) ∧ (tariff light).bill t r ≤ k
  tip : (P.Q i).E
  val : tip.val = P.v i
  sign : (P.Q i).E
  plus : ¬exact → sign = tip
  minus : exact → ∃ N : ℚ≥0, tip + sign = N • (P.Q i).costs.scalar ∧
    (P.D i).q.W ≤ ((P.ε i : ℝ) * N) * (P.D i).price.depth
  formula : (P.Q i).dir.desk.Formula script [sign] (Euler.pushDir (P.path i).lin g)

/-- Yearwise certificate for a score with salary budget `k`. -/
def Invoice (mode : Seal.Mode) (wage : ((x.scene U F m).sec mode).C.Obj → ℂ)
    (light : ℕ) (exact : Prop) (g : MvPolynomial (Option F) ℂ) (k : ℝ) :=
  ∀ i, Nonempty (P.Card i mode wage light exact g k)

end Pawn

/-- Blade credit theorem interface. -/
class Law : Prop where
  score [Serre.Available.{0}]
    {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
    {b : x.Buttons} {n : ℕ → ℕ}
    {P : Pawn x U F m p} {mode wage exact g k} :
    P.Fits b n → P.Invoice mode wage (F.light n) exact g k →
    ∀ z, BP.Score mode (XP.railPath F) (P.t.gadget U F P.a m z) (grading exact g) k wage

end OAI.NumberTheory.Langlands.LatticeModifications.Palm
