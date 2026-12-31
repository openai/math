module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Crest
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Ledger
import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Stripe
import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Budgeted.Quilt
import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Drift

/-! The divisor isometric correspondence. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

variable {D : Venue L}

variable [SlopeTensor B.R] [Grid L] [Wind L] [B.Valid] [T.Valid] [HaveSpectrum]
    [TotalOnKit B.R] [EvalPointKit B.R]

theorem Solid.correspondence (P : D.Solid) : D.Correspondence where
  depth_finite f := (P.ae_finite _).mono fun _ e => lt_top_iff_ne_top.mpr e
  depth_inCone := P.depth_cone
  profile := P.profile
  seq hp := by
    obtain ⟨r,k⟩ := P.ledger
    refine P.sequence (P.swatches ?_ hp)
    intro t ht
    refine P.swatch_flag ht (fun _ c _ me i => k.swatch_flag P.toFunded c me i ht)
  zero := P.zero
  add := P.plus
  isometry := P.isometry
  equivalent := P.equivalent
  exact := P.exactly
  takes z := (fare_gust z).takes
  translate z h := h.scale P.toHeights (eta_inv z) z.scale_pos (fare_gust z)
    (fun x X s => P.scale x z X s)

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
