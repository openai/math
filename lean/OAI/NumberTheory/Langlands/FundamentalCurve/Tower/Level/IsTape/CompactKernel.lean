module

public import OAI.NumberTheory.Langlands.FundamentalCurve.CompactArc
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Tangent

/-! Tangent kernel in compact wire coordinates. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape

open ArithmeticIntersections

variable {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
  [SecondCountableTopology T.K] {L : T.Level}
  {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} (hl : L.IsTape l)

/-- `tanKernel` as the ambient residue of `kernel`. -/
theorem tanKernel_eq_residue [HaveUnaryTape] [HaveCompactRead]
    (x : L.CompactPt) (w : NNReal) (f : Profile L.K) :
    L.tanKernel x.pt l w f = L.D.sub.incl (x.residue (hl.kernel w f)) := by
  rw [x.incl_residue]
  rw [hl.onWires.incl_kernel]
  exact dite_eq_left (hl.tape.neutral w.property)

/-- Tangent kernel at a profile-fitting width. -/
theorem tanKernel_eq_arc [HaveCompactArc]
    (x : L.CompactPt) {w : NNReal} {f : Profile L.K} (hf : f.mass ≤ w) :
    L.tanKernel x.pt l w f =
      L.D.sub.incl ((hl.arc x.label).kernel w (f.fiber x)) := by
  rw [hl.tanKernel_eq_residue, (hl.arcLaws x.label).kernel hf rfl]

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape
