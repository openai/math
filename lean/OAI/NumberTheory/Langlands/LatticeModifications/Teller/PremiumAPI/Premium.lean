module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Shared.Funds
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.AngleAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.WidenBare

/-!
# Pay comparison API at two widths
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller

open PIT Supply Wall Emission
open scoped Ac

class PremiumAPI : Prop where
  issue
    {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} {R : Roster} {S : Wall.Shape R}
    [Serre.Available.{0}]
    {Y : PairYears K T} {U : UFrame I} {F : Face} {m : T.Records}
    {p : Y.yr.Wide} {q : Y.wide.Wide} {P : Counter S F}
    {D : Deposit (m.station U F) (Y.yr.wide p m) P}
    {E : Deposit (m.station U F) (Y.wide.wide q m) P}
    {b : Y.yr.Buttons} {n : ℕ → ℕ} {r : ℝ} {s} :
    Y.Spans U r → D.Fits b n → E.Fits b n → D.Shared E r →
    P.dir.Eligible s → ∀ c,
    (Y.widen U c F m).collect r (E.passbook.issue c s) = D.passbook.issue c s

end OAI.NumberTheory.Langlands.LatticeModifications.Teller
