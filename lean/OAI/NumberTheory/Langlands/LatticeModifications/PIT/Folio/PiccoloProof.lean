module

public import OAI.NumberTheory.Langlands.LatticeModifications.Piccolo
public import OAI.NumberTheory.Langlands.LatticeModifications.Annual.Sound.SeasonGlow
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Emcee.DriveMist
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge.CartMist
import OAI.NumberTheory.Langlands.LatticeModifications.Carnival
import OAI.NumberTheory.Langlands.LatticeModifications.Certify

/-! # Piccolo patronage -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio

open DG Calibration

variable {N : Ac.{0}} [Tensor N] [Abel N] [Measured N] [TensorMeasured N] [AllLengths N]
    [Db.Law] [BUP.Law] [CanvasLaw] [CastLaw]
    [Law.PortCriterion] [Law.Calc] [LocalAPI N] [PanelLitAPI N]

private def mist (S : Store.{0}) [DirectedStore S] : Mist := ⟨_, S.tails,inferInstance,inferInstance⟩

theorem piccoloLaw : PiccoloLaw N where
  patron := by
    intro I D ι _ M F _ _ k L r m
    obtain ⟨_,v⟩ := r.production
    obtain ⟨_,_,_,s,a,⟨g⟩⟩ := r.annual
    obtain ⟨_,_,w⟩ := s.glows (U := F.U)
    obtain ⟨u⟩ := Studio.muse (U := F.bill.studio) w a g
    have h := v.valid.acoustic m
    obtain ⟨e,p⟩ := u.emcee v.valid h
    let := v.rich.finite
    refine ⟨e,r.open',?_,r.voice m,Lab.Venue.staffed (v.valid.bench m)⟩
    apply p.carnival h (mist F.hedge.bankStore)
    intro x y eq
    exact Hedge.swaps (a := k.send F.U x) (b := k.send F.U y)
      r.open'.clear (r.voice m) r.open'.bank
      (fun i => (k.weight i x).trans (eq.trans (k.weight i y).symm))

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio
