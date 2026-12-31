module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Power
public import OAI.NumberTheory.Langlands.Zoom
public import OAI.NumberTheory.Langlands.Sq.Sq
import OAI.NumberTheory.Langlands.LatticeModifications.Fitted
import OAI.NumberTheory.Langlands.ActionA.CoherentOn
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Sq.SqBasic

/-!
# Zooms at an eye

If the cuts span the heart, every power is a zoom (automatic coherence).
If the eye is backlit, `ZoomKit` provides a zoom and lifts moves
to the heart by scaling exact functors.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye

open scoped Ac

variable {B : Bench} {H : Heart} {e : B.Eye H}

section
variable (w : e.Power) (spans : ∀ Z, ∃ X, Nonempty (Sq (e.eval X) Z))

include spans

theorem Power.coherent : w.T.Coherent := by
  apply ActionA.coherent_of_ext_class AF.Exact (fun Y => (w.scales Y).exact)
    (fun _ _ => AF.Exact.seq)
  intro F G hf hg α β h Z
  obtain ⟨X,⟨q⟩⟩ := spans Z
  have co : w.T.CoherentOn (e.eval X) :=
    ((ActionA.regular_coherent B.N).on X).map w.m.promote
  have eq : α.app q.hi.obj = β.app q.hi.obj := by
    apply (hg.map_monic q.hi.incl_monic).cancel.mp
    rw [← α.natural, ← β.natural, h _ co]
  apply (hf.map_epic q.proj_epic).cancel.mp
  rw [α.natural, β.natural, eq]

def Power.zoom : e.active.Zoom B.rank :=
  ⟨w.T, w.coherent spans, w.scales, w.m, w.wr⟩

end


def powerOfZoom (z : e.active.Zoom B.rank) : e.Power :=
  ⟨z.act, z.scales, z.zip, z.wr⟩

variable [ZoomKit] (h : e.Rich) (spans : ∀ Z, ∃ X, Nonempty (Sq (e.eval X) Z))

include h spans

theorem exists_zoom : Nonempty (e.active.Zoom B.rank) :=
  ZoomKit.exists_zoom _ _ (Backlit.cover ⟨h, spans⟩) B.rank_nonneg e.rk_wr

theorem exists_zoomMove (z : e.active.Zoom B.rank) (m : B.S.Move) :
    Nonempty (e.store.ZoomMove z m) :=
  ZoomKit.exists_move _ _ (Backlit.cover ⟨h, spans⟩) m

end OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye
