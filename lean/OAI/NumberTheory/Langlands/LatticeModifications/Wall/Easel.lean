module

public import OAI.NumberTheory.Langlands.Carmine
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Payload

/-!
Comparison of chamber pages and raw determinant frames at an exchange.
-/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG

class SageExchange (R : Roster) : Prop where
  payload {S : Shape R} {r : S.Rattle}
    {i : R.I} {a : TipData R.n R.E}
    {h : (r.tip i).info = some a}
    {X : Space R.k} {G : GD X} {l l' : ℕ∞}
    {f : X ⟶ S.atlas l} {f' : X ⟶ r.dst.atlas l'}
    {F : G.Map (S.gd l) f} {F' : G.Map (r.dst.gd l') f'} {e : EStamp G} :
    r.Paint h F F' e → r.Payload h F F' e

alias Shape.Rattle.Paint.payload := SageExchange.payload

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
