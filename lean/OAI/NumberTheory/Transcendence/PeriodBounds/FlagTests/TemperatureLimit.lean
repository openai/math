module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ScreenPoints

/-!
# Convergent temperatures

Bundled convergent sequences of reals at a given stage,
for temperatures and shifts. Captures all bounded sequences.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
open Filter Topology OAI.NumberTheory.Transcendence.Schanuel.Presentation

variable {ι : Type}

structure Drop (m : ValuedScale ι) where
  seq : ι → ℝ
  lim : ℝ
  tends : Tendsto seq m.U (𝓝 lim)

namespace Drop
variable {m : ValuedScale ι}

abbrev fixed (r : ℝ) : Drop m := ⟨fun _ => r, r, tendsto_const_nhds⟩

lemma cap (a : Drop m) : Cap m.U (fun i => |a.seq i|) :=
  ⟨_, a.tends.abs.eventually (ge_mem_nhds (lt_add_one _))⟩

def ofCap (f : ι → ℝ) (h : Cap m.U (fun i => |f i|)) : Drop m where
  seq := f
  lim := limUnder m.U f
  tends := by
    obtain ⟨c,h⟩ := h
    have w : Set.Icc (-c) c ∈ m.U.map f := h.mono fun _ => abs_le.mp
    obtain ⟨x,-,hx⟩ := isCompact_Icc.ultrafilter_le_nhds _ (le_principal_iff.mpr w)
    exact tendsto_nhds_limUnder ⟨x,hx⟩

abbrev wire (X : Safe m) (a : Drop m) : Track X := Track.wire X a.seq a.cap

end Drop
end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
