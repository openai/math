module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Home
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Redeem

public import OAI.NumberTheory.Langlands.LatticeModifications.Counts

/-!
# Cashing an edict

Conditional interface (closure proof separately).
`Bond.handshake`, `FullBond.covenant` definitions suffice to obtain
the remaining fields users want, except `Ready`, `Valid` here.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory Limits DG Test Collapse Lab
open Wall Counter Covenant

/-- See also `Bond.handshake`, `FullBond.covenant`. -/
class CashLaw : Prop extends PIT.ReliefAPI, PIT.CureAPI, PIT.SquareAPI where
  ready : ∀ {R : Roster} {S : Wall.Shape R} {σ : Type} [Finite σ] {Q : Counter S σ}
    {T : Test Q.ι} {m : Q.E → T.Push} {n : ℕ}
    {C : DGCat.{0}} [Stable C] {P : Price C.triCat} (a : T.Feasible C),
    Q.Handshake T m n → P.Complete → (cash Q T m P a).Ready n
  valid : ∀ {R : Roster} {S : Wall.Shape R} {σ : Type} [Finite σ] {Q : Counter S σ}
    {T : Test Q.ι} {m : Q.E → T.Push} {n : ℕ}
    {C : DGCat.{0}} [Stable C] {P : Price C.triCat} (a : T.Feasible C),
    Q.Covenant T m n → P.Complete → (cash Q T m P a).Valid n
  counts : ∀ {R : Roster} {S : Wall.Shape R} {σ : Type} [Finite σ] {Q : Counter S σ}
    {T : Test Q.ι} {m : Q.E → T.Push} {n : ℕ}
    {C : DGCat.{0}} [Stable C] {P : Price C.triCat} (a : T.Feasible C),
    Q.Covenant T m n → P.Complete → (cash Q T m P a).register.Counts n

end OAI.NumberTheory.Langlands.LatticeModifications
