module

public import OAI.NumberTheory.Langlands.DisplacementEnvelope
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Trail
public import OAI.NumberTheory.Langlands.FundamentalCurve.Length
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsogenyLoss
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.TransverseBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Debit

/-! Envelope moves. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith

variable {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
  [HaveResidual] [TotalKit B.R] {L : T.Level}

theorem wandering_of_transverse {A C : L.H.Bundle} {f : Mor A.gen C.gen}
    (hf : A.Rat C f) (ht : L.transverse (A.domain C f).quot = 0)
    (x : L.Pt) (hx : ¬ IsCompact (MulAction.orbit L.Z x)) :
    A.StrictAt C x.toPoint f := by
  have := hf.torsion_fee
  rw [L.transverse_eq, sub_eq_zero] at ht
  exact ⟨hf, HaveResidual.vanish ht hx⟩

theorem Envelope.move {p d : L.CompactPt → ℝ} {u : L.H.Isogeny}
    (h : L.Envelope u (p - d) (p + d)) (r : 0 < u.src.rank) :
    L.Move u.src u.tgt p d 0 := by
  have a : L.transverse (u.src.domain u.tgt u.hom).quot = 0 :=
    L.transverse.debit_zero u.integral
  have b : L.transverse (u.tgt.domain u.src u.inv).quot = 0 := by
    rw [u.domain_inv]
    exact h.pure
  refine ⟨r, u.gen, ⟨u.rat, wandering_of_transverse u.rat a, fun x => h.lower x⟩,
    ⟨u.inv_rat, wandering_of_transverse u.inv_rat b, fun x => ?_⟩, ?_⟩
  · rw [show -p - d = -(p+d) from by abel]
    exact h.upper x
  · exact (add_le_add a.le b.le).trans (by simp)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
