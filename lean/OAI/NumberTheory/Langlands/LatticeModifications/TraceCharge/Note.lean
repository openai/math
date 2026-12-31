module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Created
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FullToneAPI

/-! # The integrand in the center trace calculation -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Moray Wall AG AG.Space
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit}
  {Q : (g.shape g.base).Center}
  [ChowBM (l.roster Unit).k] [Biv (Space (l.roster Unit).k)]
  [Good (pt (l.roster Unit).k)] [AG.Orientation (l.roster Unit).k]
  [MarkActionLaws (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]
  [ChainOrientation (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]
  [TileOrientation (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]
  [MarkProper (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]

variable (t : Locker.Request Q) (C : Canvas (l.setting Unit))

/-- Single contribution to the integrand at state auxiliary exponent e:
transpose of the center creation at the complementary exponent. -/
def tone (e : Powers g) (a : MarkCH C.rep (plan g).word) :
    (Canvas.full (l.setting Unit)).space :=
  C.echo (MarkCH.act C.rep (Corr.transpose (created t ((plan g).dim - e))) a)

/-- Integral density, all auxiliary powers. -/
def voice (α : State g C) :
    (Canvas.full (l.setting Unit)).space :=
  ∑ e ∈ Finset.Iic (plan g).dim, tone t C e (α e)

/-- Geometric payoff: period integrated over the plaque, in the given frame. -/
def note (t : Locker.Request Q) (v : S.FanMap) (C : Canvas (l.setting Unit))
    (α : State g C) : ℂ :=
  total l v (voice t C α)

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

