module

public import OAI.NumberTheory.Transcendence.Eff.QuotDefs
public import OAI.NumberTheory.Transcendence.Eff.Tactic

/-! Interface: deciding membership in finitely generated polynomial ideals. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

class MvIdealDec.{u,v} : Prop where
  can : Can (ALL (ι : Type u) (K : Type v) [Field K] [ERep ι] [ERep K],
    decEqE ι ⟶ₑ fieldOps K ⟶ₑ decEqE K ⟶ₑ
    INPUT (I : Ideal (MvPolynomial ι K)) (p : MvPolynomial ι K),
      getE (p ∈ I))

attribute [effect] MvIdealDec.can

end OAI.NumberTheory.Transcendence.Effective
