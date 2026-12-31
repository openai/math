module

public import Mathlib.Data.Pi.Interval
public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.State
public import OAI.NumberTheory.Langlands.LatticeModifications.CrownSignet
public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Civil
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.CreditLine

/-! # Salary of a general bounty -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Wall AG AG.Space _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit}
  [ChowBM (l.roster Unit).k] [Biv (Space (l.roster Unit).k)]
  [Good (pt (l.roster Unit).k)]
  [MarkProper (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]
  [WTProgram (l.roster Unit)]
  {D : Diadem g} {σ : Type} [Finite σ] {d : Wall.Dial (g.shape g.base) σ}
  {V : Venue (orthant σ)}
  (b : (D.A.alcove d).Bounty V)
  (C : Canvas (l.setting Unit)) (α : State g C)

abbrev endowment :=
  ∑ e ∈ Finset.Iic (plan g).dim, b.wide () (mid S) e C (α e)

lemma Civil.backs
    [MarkActionLaws (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]
    (civil : Civil D.A d)
    {T} (h : b.Pays T) (v : V.Staffed) :
    V.Through (ic 1) (endowment b C α) :=
  (V.creditLine (ic 1)).sum_mem fun _ _ => civil.through h v ..


end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

