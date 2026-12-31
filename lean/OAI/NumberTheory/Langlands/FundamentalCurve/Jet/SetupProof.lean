module

public import OAI.NumberTheory.Langlands.PortAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SourceAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TransferAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Separation.SeparationClips
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Regular
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.WideEnough.Widen
import OAI.NumberTheory.Langlands.Profile.Weight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.FullBox

/-!
# Phase systems give the setup
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

theorem setup_of_transfer [HaveTapeSource] [HaveTapeTransfer] : SetupAPI := by
  refine ⟨?_⟩
  intro R _ P L t G _ _ _ _ _ _ _ _ l m ph
  have firm (f) (r : l.Regular f) : Firm l f := by
    refine ⟨r, ?_⟩
    have h (w) (hw : f.mass < w) :
        -((t.T w).d (l.kernel w f)).toReal =
          ((w-f.mass)*f.moment + (l.energy f.signal).toReal) * t.mult := by
      rw [← div_eq_iff ph.tape.mult_pos.ne',
        ← Tape.Label.height_toReal ph.tape (f.mass_nonneg.trans hw.le),
        ph.affine _ _ hw, energyHeight, ENNReal.toReal_add ENNReal.ofReal_ne_top
          ((ph.energy_ne_top f).mpr r),
        ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hw.le) f.moment_nonneg)]
    intro w w' hw hw'
    linarith only [h w hw, h w' hw']
  refine ⟨⟨?_, ph.tape, ph.label, ph.separation, ph.source_good⟩, firm⟩
  refine WideEnough.of_pool
    (fun B => firm _ (ph.label.regular_profile ph.tape B)) ?_
  exact (ph.separation.dense_regular ph.tape ph.label).mono
    (fun _ h => ⟨firm _ h.1, h.2, fun B => firm _ (h.1.clip ph.label ph.tape B)⟩)

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
