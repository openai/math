module

public import OAI.NumberTheory.RankCircuits.Freeze.Prong

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Arena Square HX Crystal.Deck Tunnel Harp Dynamo Hearth VF St

set_option synthInstance.maxSize 4096

variable {g : Scale} {z : Archive} {s : Slot}

variable [PlaceAPI]
variable [Rails]
variable [z.Ukulele] [z.Printer] [z.Airtime]
variable [z.Weld] [z.RichHarp]

set_option linter.unusedSectionVars false
variable [SQ.Passage]

namespace Cruise.Presto
variable {R : Cruise z} (h : R.Presto)
include h

theorem instrument (x : Port z.E → ℝ) :
    ∃ v, R.Rings v x := by
  obtain ⟨_,v,_⟩ := h.played
  refine ⟨_,tracks_snap (by trop only [v.time]) ?_⟩
  rw [flash_norm]; trop only [stdLight_bound z.E x]

theorem tuned (x : Dot z.E → ℤ) :
    R.Rings (tracePole z.E R.C.gamma (idir x)) (pixelVector z.E x) := by
  obtain ⟨_,v,_⟩ := h.played
  exact v.ready.trace_tracks z.E R.k (by trop only [v.time]) _

end Cruise.Presto

theorem pixelVector_nonzero {E : EC.Env} {x} (n : x ≠ 0) : pixelVector E x ≠ 0 := by
  intro e; apply n
  ext i
  simpa [pixelVector] using congrFun e (.inl i)

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
