module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Chart
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Portico

/-!
# Arc compatibility required of porticoes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG

namespace Portico
variable {R : Roster} {S S' : Shape R}
  {O : Layer S} {O' : Layer S'} {T : Trait S} {T' : Trait S'}
  {M : Model O T} {N : Model O' T'} {U : Space R.k} {src : U ⟶ M.space}
  {A : Ordnance S} {B : Ordnance S'}

/-- Related calls can use roofs. An arc matching the source call
transfers through the portico to one matching the target call (up to
replacement by a call with the same runs on all rigs), with a prescribed
relation on their residual badges. -/
def Hears (a : Portico M N src) (σ : A.D.Stone → B.D.Stone)
    (dot : Badge S' R.home → Badge S R.home → Prop) (r : B.Call → A.Call → Prop) : Prop :=
  ∀ (c : A.Call) (d : B.Call), c.Available → d.Available → r d c →
    ∀ u : U c.F.ring,
    core.proj R.p _ (M.flexBase.app (src.app u)) = (c.t : c.F.ring) →
    O.base.app (M.map.app (src.app u)) = (S.forget le_top).app c.p.data →
    ∃ p : Pilot S' c.F,
      O'.base.app (N.map.app (a.tgt.app u)) = (S'.forget le_top).app p.data ∧
      dot p.badge c.p.badge ∧
      ∀ X : B.Rig, (⟨c.F,c.t,p,σ c.d⟩ : B.Call).run X = d.run X

end Portico

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
