module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.CrossAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Premium
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Roster

/-!
# Earning horizontal identities

Same inputs as `Earn.claim`; use the face term with arbitrary relation and
uniqueness of prices.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open AG Space Wall GD Rialto Filter Earn

theorem Earn.cross (R : Roster)
    [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChernAPI R.k]
    [CourtAPI] [AmpleAPI] [Grass.API] [MassAPI R.k]
    [BevAPI R.k] [ChowModelAPI R.k] [Accept.API R.k]
    [ChartedAPI R.k] [FloorAPI R.k] [StampAPI] : CrossAPI R where
  horizontal := by
    intro S l E P a z idx b I i f bare A c c₀ n σ _ d u cu wr fr tm tb ba hd hu U coin p hp
    have h : Holding z idx b f bare A c c₀ n d u :=
      holding cu (wr.blow _ cu) fr tm tb ba hd hu
    let B := A.roster d
    have : B.Rich := A.roster_rich ba hd
    refine (h hp coin).mono ?_
    rintro X ⟨w,_,pw,_,t⟩ _ v pv
    have eq : v = w := (B.healthy X).full.eCost_inj (tm.unique pv pw)
    rw [eq]
    exact t.face

end OAI.NumberTheory.Langlands.LatticeModifications
