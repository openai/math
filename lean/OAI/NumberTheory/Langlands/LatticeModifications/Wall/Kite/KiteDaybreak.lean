module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Kite.Cargo.KitePledge
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.KiteReadyAPI.KiteReady

/-! # Daybreak on calibrated cargo -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Kite
open AG AG.Wing

lemma daybreak (R : Roster) [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
    [ChernAPI R.k] [StampAPI] [ChartChow R.k] [AG.Good (Space.pt R.k)]
    [FlatCyclesAPI R.k] [ChowModelAPI R.k] [FlatAPI R.k]
    [ECyAPI R.k] [ChartDimAPI R.k] [EulerOnAPI R.k]
    [EulerAPI R.k] [CarrierAPI R.k] [WingAPI R.k R.p]
    [MorningAPI R] [KiteReadyAPI R] : Dawn R where
  rise {S _ l _ _ _} h le u := by
    obtain ⟨_,_,e,_⟩ := KiteReadyAPI.ready h
    have : NeZero l := ⟨h.level.ne'⟩
    exact day (MorningAPI.morning S l) h e u (u.pledge h e.foot) le

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Kite
