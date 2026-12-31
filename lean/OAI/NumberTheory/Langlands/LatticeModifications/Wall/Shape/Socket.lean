module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bare
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.ArborAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bed
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.High
public import OAI.NumberTheory.Langlands.AG.GD.TilePort

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open AG Filter

variable {R : Roster} (S : Shape R)

public structure Socket (l : ℕ) : Prop where
  fits : S.Fits 1 l
  tiled : (S.gd l).Tiled
  base : (S.gd l).TileBase

public lemma socket [S.BedAPI] [ChartedAPI R.k] (a : ArborLaw) :
    ∀ᶠ A in S.ordHigh, ∀ l, A.floor ≤ l → S.Socket l := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp (a S)
  refine eventually_ordHigh.mpr ⟨n + (1 + S.buffer), ?_⟩
  intro A h l hl
  have : NeZero l := ⟨by omega⟩
  refine ⟨⟨zero_lt_one,?_⟩,(hn l (by omega)).tiled, (S.bed l).charted,
    fun t hx => ((S.bed l).fresh.base t hx).1.reduced⟩
  rw [throttle]
  exact_mod_cast show 1 + S.buffer ≤ l from by omega

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
