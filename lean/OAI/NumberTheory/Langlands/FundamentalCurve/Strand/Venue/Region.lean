module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Residual
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Ledger
import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.Tail

/-! Region-wise totals. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

variable {D : Venue L}

variable [TraceKit B.R]

lemma total_tensor (D : Venue L) (x) (A : L.H.Bundle) (M) :
    D.total x (A.obj ⊗ₒ M) = ENNReal.ofReal A.rank * D.total x M := by
  let i := realizer L
  change (D.eye x).loss (i.c (A.obj ⊗ₒ M)) = _
  rw [Gauge.loss_iso (D.eye x) (((fare_realizer L).tensor A.obj M).some).symm]
  have h : Bundle.rank (i.bundleAF A) = A.rank := i.rank_eq _
  exact ((D.eye x).loss_tensor_bundle (i.bundleAF A) _).trans
    (congrArg (fun r => ENNReal.ofReal r * D.total x M) h)

lemma Budgeted.region (P : D.Budgeted) (V : Set L.Pt) :
    IsTorsionSize (fun M => ∫ x in V, (D.total x M).toReal ∂eta L) where
  nonneg _ := integral_nonneg fun _ => ENNReal.toReal_nonneg
  add {X Y Z _ _} _ h := by
    have : IsTorsion X := .of_monic h.monic
    have : IsTorsion Z := .of_epic h.epic
    rw [← integral_add (P.integrable X).restrict (P.integrable Z).restrict]
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [P.ae_finite X,P.ae_finite Z] with x hx hz
    rw [← ENNReal.toReal_add hx hz]
    exact congrArg _ ((D.eye x).loss_short ((realizer L).exactC h))
  tensor A X _ := by
    rw [← integral_const_mul]
    have h : 0 ≤ A.rank := L.H.rank_nonneg _
    simp [D.total_tensor, ENNReal.toReal_ofReal h]

lemma Solid.residual {r} (P : D.Solid) (H : D.Ledger r) : D.Residual r where
  finite M _ := (P.ae_finite M).mono fun _ => lt_top_iff_ne_top.mpr
  integrable := P.integrable
  split M _ := by rw [H.eqn,add_sub_cancel]
  size := H.size
  region := P.region
  vanish M N _ _ := by rw [H.eqn,P.real_exact,sub_self]

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
