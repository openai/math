module

public import OAI.NumberTheory.Langlands.PortAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.WindowIso
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Sharp.QLSharp
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.PacketDensity

/-!
# Local quotient isomorphisms from radix loss
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable {l : t.Label G} {m : Sample P G}
variable {port : Port L}

variable [TotalKit R]

theorem radLoss_slot (ht : t.Valid) (B) : RadLoss l (.slot B) := by
  intro w w' f p _ _ hp hw
  exact (ht.sharp B hp hw).lossAt _

theorem PacketLaws.radWindow [Bundle.HaveQLoss R] (h : PacketLaws l)
    (hr : RadLoss l port) : RadWindow l port := by
  intro w w' f p hf hp hw v hv s hs
  rcases le_or_gt f.mass 0 with hm | hm
  · exact WindowIso.top (h.top hf hm) (h.top (hf.up hw) hm)
  obtain ⟨g,hg,K⟩ := h.double le_rfl hf hf hm
  refine WindowIso.limit ((h.continuous hf.valid).continuousAt.tendsto.comp hg)
    ((h.continuous (hf.up hw).valid).continuousAt.tendsto.comp hg) fun n => ?_
  obtain ⟨_,k,_⟩ := K n
  exact WindowIso.of_loss s (h.radIso k.fits k.regular hp hw)
    (hr k.toFirm k.broad hp hw) hv

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
