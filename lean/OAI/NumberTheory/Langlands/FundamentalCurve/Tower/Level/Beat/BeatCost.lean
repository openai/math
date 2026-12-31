module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Beat.BeatDepth
public import OAI.NumberTheory.Langlands.FundamentalCurve.Length
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Transverse
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.BundleStrict
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Debit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Locality

/-! Beats spend no transverse degree. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Beat

open ArithmeticIntersections Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {L : T.Level} {a b : ℝ} {v : Option Nat.Primes}
  {A D : L.H.Bundle} {f : Mor A.obj D.obj}

theorem torsion (h : L.Beat v a b A D f) : IsTorsion f.range.quot := by
  rw [← h.invDomain]; exact h.invRat.torsion_fee

variable [TotalKit B.R] [B.Valid]

theorem spent [HaveCompact] (h : L.Beat v a b A D f) :
    L.H.deg f.range.quot = ∑' w, L.compactLength w f.range.quot := by
  have := h.torsion
  refine le_antisymm ?_ (L.tsum_compactLength_le _)
  rw [← sub_nonpos]
  refine (L.residual_le_sub_compactLength v _).trans (sub_nonpos.mpr ?_)
  rw [compactLength, Place.total_eq_deg _ h.killed.isLocal, (L.horiz false).realize.deg_eq]

theorem inv_debit [HaveCompact] (h : L.Beat v a b A D f) :
    L.transverse.debit D A h.iso.iso.inv = 0 := by
  have e := L.isBoundedSize_sub_compactLength.toIsTorsionSize
  unfold compactLength at e
  rw [TorsionLength.debit, h.invDomain, transverse, dite_eq_left e]
  exact sub_eq_zero.mpr h.spent

theorem inv_wandering [T.Valid] [HaveResidual] (h : L.Beat v a b A D f)
    (x : L.Pt) (hx : ¬ IsCompact (MulAction.orbit L.Z x)) :
    D.StrictAt A x.1 h.iso.iso.inv := by
  have := h.torsion
  refine ⟨h.invRat, ?_⟩
  rw [Bundle.obsDefect, h.invDomain]
  exact HaveResidual.vanish h.spent hx
