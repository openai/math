module

public import OAI.NumberTheory.Langlands.FundamentalCurve.CompactArc
import OAI.NumberTheory.Langlands.FundamentalCurve.CompactDates
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactPt.CompactHigh

/-!
# The quotient used for O14 at infinity

As in the choice in O13, the quotient of the tape for a constant duration
at infinity can be taken to be the slot specialized at a horizontal
tangent for the scalar patch of that mass (a profile depending only on
time). This follows without the O13 factorization step: our direct
computation applies to every slot.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
open _root_.MeasureTheory

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

private theorem scalar_fiber [L.CompactLaws] [SecondCountableTopology L.K]
    {x : L.CompactPt} (hx : x.label = none)
    (f : Profile L.K) (hf : ∀ z u : L.Z, z.1 = u.1 → f z = f u) :
    f.fiber x =ᵐ[L.compactLaw x.label] fun _ => f.mass := by
  have e : f.fiber x =ᵐ[L.compactLaw x.label] fun _ => f.fiber x x := by
    filter_upwards [x.ae_compactLaw_orbit] with y hy
    obtain ⟨z,rfl⟩ := hy
    obtain ⟨g,hg,hgz⟩ := (x.times z.1.toAdd).mp (by rw [hx]; trivial)
    refine Eq.trans ?_ (congrArg (f.fiber x) hg)
    rw [Profile.fiber_smul, Profile.fiber_smul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun d => hf _ _ (congrArg (· * _) hgz.symm)
  simpa [← x.integral_fiber, integral_congr_ae e] using e

open ArithmeticIntersections

public theorem IsTape.scalar_kernel
    [HaveCompactArc] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
    {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} (hl : L.IsTape l)
    {x : L.CompactPt} (hx : x.label = none)
    (f : Profile L.K) (hf : ∀ z u : L.Z, z.1 = u.1 → f z = f u)
    {w : NNReal} (hw : f.mass ≤ w) :
    x.residue (hl.kernel w f) = (hl.arc none).kernel w (fun _ => f.mass) := by
  have h : Arc.EndDate (L.compactLaw x.label) w (fun _ => f.mass) :=
    ⟨fun _ => integral_nonneg f.nonneg, measurable_const, integrable_const _, by simpa⟩
  rw [← hx]
  have a := hl.arcLaws x.label
  exact (a.kernel hw rfl).trans <|
    (a.shows (x.endDate hw)).toReady.kernel_congr_ae (a.shows h).toReady (scalar_fiber hx f hf)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
