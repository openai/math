module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Facade.FacadeTile
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Chevron.ChevronCash

/-! Wick smallness and offset matching by horizontal alignment. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Facade
open DG Lab Supply PIT _root_.CategoryTheory _root_.Filter Topology

variable {r : Wall.Roster} {I : Type} {S : Wall.Shape r} {B : Machine I}
  {x y : Pod S B} {v : Arena S B} {o : v.Bids} {M : Metal}
  {W : Stall v o M} {K : Key} {sat : ℚ}


namespace Tile.Mirrors

variable {T : Tile W K} (m : T.Mirrors sat x y)
include m

lemma target (a b : ℚ) :
    qr (v.target y sat a b) = T.A.split (hand v x) (hand v y) a b 0 := by
  rw [Azimuth.split,m.ap,m.fee,Arena.target,Mount.target,map_smul,hand,hand]
  simpa using v.m.wing x.H y.H a 0 (b-sat)

lemma shift (a b : ℚ) : ∃ r : ℂ, rc (qr (v.target y sat a b)) =
    rc (T.A.locus a b) + r • rc (hand v x - hand v y) := by
  rw [m.target]
  apply m.pair.shift_split

lemma tick (L a : ℚ) :
    qr (v.tick x y sat L a 0) =
      T.A.split (hand v x) (hand v y) a (2*L*a) (L*a) := by
  rw [Arena.tick,zero_add,map_smul,map_smul,v.m.wing,Azimuth.split,m.ap,m.fee,hand,hand,
    show ((2*L*a:ℚ):ℝ)-sat-↑(L*a) = ↑(L*a-sat) by push_cast; ring]

end Tile.Mirrors

lemma Wick.small {q : Award x y} {T : Tile W q.K} (m : T.Mirrors sat x y)
    {C : DGCat.{0}} {f : Hear C} {Γ : Enh C ((v.test o).Rep M.C)}
    (h : Wick W q sat f Γ) :
    T.fan.Small q.amount Γ f := by
  obtain ⟨L,t⟩ := h
  refine ⟨q.K.C - 2*L,fun z hz X => (t z hz X).congr fun a => ?_⟩
  rw [show z + ↑((q.K.C - 2*(L:ℝ))*a) = q.K.source a (↑(2*L*a):ℝ) z by
    unfold Key.source; push_cast; ring,
    ← m.fare a (2*L*a) hz (by rw [m.tick]; apply m.pair.shift_split)]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Facade
