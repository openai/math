module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment.Pattern
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brocade.Thin
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Formula
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brocade.Burst
public import OAI.NumberTheory.Langlands.LatticeModifications.Discharge
public import OAI.NumberTheory.Langlands.LatticeModifications.Pennant
public import OAI.NumberTheory.Langlands.LatticeModifications.EagleLift
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.HingeAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.VaultAPI

/-!
# Criterion for marker price and WP price

Given an oriented bare market and a marked market whose stencil form
is obtained by moment transfer, and with nested-fee desk relations,
pay the latter out of the former.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment

open Wall AG Filter

set_option autoImplicit false

variable {R : Roster} {S : Shape R}

structure Kit (P : Pattern S.Panel) (m₀ m : Brocade S) (A : Ordnance S)
    {σ : Type} [Finite σ] (d : Dial S σ) (u : S.Panel → σ → ℝ)
    (c₀ : m₀.Seal A.D) (c : m.Seal A.D) (n : ℕ+) : Prop where
  sound : P.Sound S.dim
  form : m.form = P.form m₀.form
  dial : d.Valid
  lifts : d.Lifts u
  bare : m₀.Trade A c₀ n
  trade : m.Trade A c n
  folded : ∀ U, A.D.Coin U → ∀ᶠ X : A.Rig in atTop,
    let Q := (A.alcove d).q X
    ∃ v w : Q.E, v + w = (n : ℕ) • Q.desk.top ∧
      m₀.Prices c₀ n U X (Q.costs.eCost v) ∧ Q.desk.ZeroOn [v,w] (Q.npoly P.A u v)
  inset : ∀ U, A.D.Coin U → ∀ᶠ X : A.Rig in atTop,
    let Q := (A.alcove d).q X
    ∃ v w : Q.E, m₀.Prices c₀ n U X (Q.costs.eCost (v + w)) ∧
      m.Prices c n U X (Q.costs.eCost v) ∧ Q.desk.ZeroOn [w] (Q.npoly P.B u v)
  thin : m.Thin A d c n u P.m

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k]
  [Good (Space.pt R.k)]

class ReelAPI (S : Shape R) : Prop where
  prize {P : Pattern S.Panel} {m₀ m : Brocade S} {A : Ordnance S}
    {σ : Type} [Finite σ] {d : Dial S σ} {u c₀ c n} {ν : A.D.Trace} :
    Kit P m₀ m A d u c₀ c n → A.Epoch → A.Forge → A.D.Balanced ν →
    (∀ X, m₀.Prize A c₀ n ν X ((A.belt ν).crop X)) →
    ∀ X, m.Prize A c n ν X ((A.belt ν).crop X)
  burst {P : Pattern S.Panel} {m₀ m : Brocade S} {A : Ordnance S}
    {σ : Type} [Finite σ] {d : Dial S σ} {u c₀ c n} {ν : A.D.Trace} {f : Fan S} :
    Kit P m₀ m A d u c₀ c n → A.Epoch →
    ∀ F : A.Fort f, F.Vetted → (∀ i, (F.X i).Pennant) → (∀ i, (F.X i).Lift) →
    A.D.Balanced ν →
    (∀ i, m₀.Burst A c₀ n ν f (F.X i) ((F.vault ν).crop i) (m₀.discharge f)) →
    ∀ i, m.Burst A c n ν f (F.X i) ((F.vault ν).crop i) (m.discharge f)

end OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment
