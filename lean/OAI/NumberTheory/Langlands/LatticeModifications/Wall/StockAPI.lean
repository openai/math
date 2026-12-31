module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Keyed.Key
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Chronicle
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CenterSensor
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Body

/-!
# Stock and key activation interfaces
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

class AmberKeyAPI (R : Roster) : Prop where
  keyed {S : Shape R} [Subsingleton R.I] (A : Ordnance S) :
    A.Body → A.Keyed

class AmberStockAPI (R : Roster) [ReelBase R] : Prop where
  stock {S : Shape R} {c : S.Center} {T : Trait S} {n : ℕ+} (L : c.Latch T n)
    (sensors : ∀ {q : Eon} (h : q.Valid S 0) (k : L.level ≤ q.l),
      Nonempty (L.Sensor h k))
    (A : Ordnance S) :
    A.Body → A.D.Portrait → L.Stocked A

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
