module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Chronicle.Blue
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brocade.Burst
public import OAI.NumberTheory.Langlands.LatticeModifications.Discharge
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.VaultAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Wellspring

/-!
# Treasure

Bare currency credential: Trade, ordinary and weighted peak cost formulas.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Chronicle
open AG Space Reservoir

variable {R : Roster}
  {S : Shape R} {c : S.Center} (k : c.Chronicle)

section
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k]
  [Good (pt R.k)]

structure Treasure : Prop where
  blue : k.Blue
  prize {A : Ordnance S} {n} :
    A.T.Clips n → A.Body → A.Forge →
    ∀ {ν}, A.D.Balanced ν → ∀ X,
      k.market.Prize A () n ν X ((A.belt ν).crop X)
  burst {A : Ordnance S} {n} :
    (∀ i, 0 < S.panelDim i) → A.T.Clips n →
    ∀ {ν}, A.D.Balanced ν →
      ∀ {f} (F : A.Fort f), F.Vetted → ∀ i,
        k.market.Burst A () n ν f (F.X i) ((F.vault ν).crop i) (k.market.discharge f)

end

variable {k}
open scoped Flume

lemma Treasure.ready [Flume] (t : k.Treasure)
    {r : Reservoir} (h : wellspring.Fits r) :
    k.market.Ready r where
  pos := t.blue.pos
  trade A _ n := t.blue.usable A n
  prize {A} _ n {ν} {e} u acc X := by
    have ⟨forge,eq⟩ := h.takes acc
    rw [eq]
    exact t.prize (.inl u.solid) e.body forge (h.average acc).toBalanced X

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Chronicle
