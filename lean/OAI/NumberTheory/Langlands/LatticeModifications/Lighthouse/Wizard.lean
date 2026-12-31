module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Aura
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Stable
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth

/-! Fee parity law in a unary cabin. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lighthouse

open scoped Ac
open PIT LongBridge Ministry Clerk Supply

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Worth.Mask S}
  {e : Eagle s Ω} {I : Type} {M : Machine I} {L : Lamps M} {h : Holders L}

variable [Serre.Available.{0}] {r : PIT.Station I}

structure Parity (Q : Ministry.Floor r h e) (paint : Worth.Paint S r) : Prop where
  earns {x b y b'} : Audience r x b → Audience r y b' →
    ∀ d {f}, e.P.O.Valid f → ∀ z, (chest Q d f x b).Earns (chest Q d f y b') z
  natural (T : Clerk.Scope Ω) {x b y b'} :
    Audience r x b → Audience r y b' →
    ∀ {d f} {j : ℚ}, e.P.O.Valid f → 0 < j →
    Fund Q paint d f x j → Fund Q paint d f y j →
    let X := chest Q d f x b
    let Y := chest Q d f y b'
    ∀ z m, X.map Y z ≫ₐ Y.beta Ω j m = X.beta Ω j m ≫ₐ X.deltaMap Ω j Y z

class Wizard : Prop where
  parity
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Worth.Mask S}
    {e : Eagle s Ω} {I : Type} {M : Machine I} {L : Lamps M} {h : Holders L}
    {r : PIT.Station I} {Q : Ministry.Floor r h e} {paint : Worth.Paint S r} :
    Wealth M → r.U.CI → Bank Q paint → Aura Q paint → Q.Stable → Parity Q paint

end OAI.NumberTheory.Langlands.LatticeModifications.Lighthouse
