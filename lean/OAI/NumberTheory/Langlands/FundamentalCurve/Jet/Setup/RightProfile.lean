module

public import OAI.NumberTheory.Langlands.PortAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Regular
import OAI.NumberTheory.Langlands.Profile.Translate

/-!
# Right translation preserves regularity and firmness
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

namespace Setup

variable [Ambient R] [T2Space G] [SecondCountableTopology G] [KernelAPI]
variable (h : Setup l m) {f : Profile G} {w : ℝ}
include h

open TimeGroup

theorem d_right (z : TimeGroup G) (hw : 0 ≤ w) :
    (t.T w).d (l.kernel w (f.right z)) = (scale z : EReal) * (t.T w).d (l.kernel w f) := by
  have sec := h.good.sectionLaws
  exact (congrArg (jetSource l |>.T w).d (sec.act_ker hw f z).symm).trans
    (sec.d_act (sec.core_ker hw f) z)

theorem regular_right (z : TimeGroup G) (hf : l.Regular f) : l.Regular (f.right z) := by
  have i : l.Interpolates := fun _ hw => h.good.rk_ker hw
  obtain ⟨w,hw⟩ := exists_gt (f.right z).mass
  have nw := (f.right z).mass_nonneg.trans hw.le
  apply (i.kernel_rat_iff h.label h.tape hw).mp
  rw [← Bundle.d_ne_bot, h.d_right z nw, (hf.kernel_rat h.label h.tape nw).d_eq, ← EReal.coe_mul]
  exact EReal.coe_ne_bot _

theorem firm_right (z : TimeGroup G) (hf : Firm l f) : Firm l (f.right z) := by
  refine ⟨h.regular_right z hf.regular, fun hw hw' => ?_⟩
  rw [Profile.mass_right] at hw hw'
  rw [h.d_right z (f.mass_nonneg.trans hw.le), h.d_right z (f.mass_nonneg.trans hw'.le),
    EReal.toReal_mul, EReal.toReal_mul, ← mul_sub, hf.affine hw hw',
    Profile.moment_right, EReal.toReal_coe, scale]
  ring

end Setup

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
