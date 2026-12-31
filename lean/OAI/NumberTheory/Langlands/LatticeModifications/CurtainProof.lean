module

public import OAI.NumberTheory.Langlands.CurtainDye
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.InPrint.BookCurtain
public import OAI.NumberTheory.Langlands.CurtainTicket
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.WriterSpan

/-! # Curtain Law -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open Lab Calibration

variable {N : Ac.{0}} [Tensor N] [Abel N] [Measured N] [TensorMeasured N]
    [Law.Calc] [DyeAPI N] [BookLaw]

theorem curtainSampleLaw [Law.EnvelopeAPI] [BUP.Law] [Price.InitialAPI] :
    CurtainSampleLaw N where
  sample s h sc g := by
    obtain ⟨t,u,⟨m⟩⟩ := h.sample sc g
    exact ⟨t,u,⟨m⟩,fun _ c a => u.curtain ⟨h.stock.finite,_,h.bench⟩ (base_mem _)
      (h.admits sc m (g.mono fun _ b _ => b.dyed) c a)⟩

theorem curtainLaw [CurtainSampleLaw N] [SealLaw] : CurtainLaw N where
  invariant a := by
    intro _ _ i
    have g := a _ (base_mem _)
    exact Complex.ext ((vector_of_dir g.1).charge.iso i) ((vector_of_dir g.2).charge.iso i)
  closed v h _ hz := h.closed v hz
  writer v h := v.writer_mem _ (fun _ hz => h.curtain v hz (h.lit hz).admits)
  draws v h m hz hw d _ a := h.curtain v hz (d.admits m (a _ hw))
  ticket c l h k b x a := h.ticket l c k b x a

end OAI.NumberTheory.Langlands.LatticeModifications
