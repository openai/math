module

public import OAI.NumberTheory.Langlands.LatticeModifications.Locker.Plain
public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.State
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AmberFlare

/-! # Incidence prescription -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Moray Wall AG AG.Space
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit}
  {Q : (g.shape g.base).Center}

/-- At each auxiliary exponent the coefficient: 1 for bare, or
the prescribed graph coefficient. -/
def script : Locker.Request Q → Q.Ink
| .bare _ => 1
| .marker _ _ q => q

variable
  [ChowBM (l.roster Unit).k] [Biv (Space (l.roster Unit).k)]
  [AG.Orientation (l.roster Unit).k]
  [ChainOrientation (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]
  [TileOrientation (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]

/-- Creation class at auxiliary coefficient e. -/
def created (t : Locker.Request Q) (e : Powers g) :
    Corr (l.roster Unit).p (l.roster Unit).k [] (plan g).word :=
  Q.a.imprint _ _ (script t e)

lemma made_salon (t : Locker.Request Q) (b : t.Package) (Y) :
    (t.salon b Y).flare.made = created t := by
  cases t <;> rfl

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

