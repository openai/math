module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Brass
public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Standard
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Head

/-! # Eligibility of a unary price for Gold -/

@[expose] public section

noncomputable section
open Set

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold

open Mandate Wall
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {P : Site l y}

/-- Stone support separated at the Era mask. -/
structure Prong (l : S.Scope p) (Ω : Worth.Mask S)
    (U : Set (l.setting Unit).Stone) : Prop where
  coin : (l.setting Unit).Coin U
  small : IsCompact (closure (under l U))
  clear : Clear l (under l U) Ω

/-- The two requirements:
* Separation of the stone support;
* A spliceable unary premium mechanism realizing the price on that stone.

These can be checked at the level of a single Head; the role and Station
particulars don't occur. -/
def Pawn (H : Head P) (Ω : Worth.Mask S) (X : H.D.Rig)
    (e : (H.counter false X).E) : Prop :=
  ∃ U, Prong l Ω U ∧
    ∃ (m : Brocade (H.rise.shape H.rise.base)), ∃ c n,
    m.Trade H.D.A c n ∧ 1/4 ≤ m.aperture ∧
    (∃ b, m.Splice H.D.A c n b) ∧
    m.Prices c n U X ((H.counter false X).costs.eCost e)

lemma Prong.focus {Ω : Worth.Mask S} {U : Set (l.setting Unit).Stone} {A}
    (c : (l.setting Unit).Coin U)
    (small : IsCompact (closure A)) (clear : Clear l A Ω)
    (sub : under l U ⊆ A) :
    Prong l Ω U where
  coin := c
  small := small.of_isClosed_subset isClosed_closure (closure_mono sub)
  clear := by
    intro a ha
    exact clear a (closure_mono sub ha)

end OAI.NumberTheory.Langlands.LatticeModifications.Gold
