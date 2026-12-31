module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch.LatchMeters
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.LScalar
import OAI.NumberTheory.Langlands.FundamentalCurve.PointBasic

/-! # Changing weight of a band -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch
open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}


variable {L : T.Level} [SlopeTensor B.R] {D} {a b : L.CompactPt → ℝ}

theorem Band.weight {m} (h : Band L m D a b) (V : L.H.Bundle) :
    Band L (m * V.rank) (D ⊗ₒ V.obj) a b where
  lower x _ ht lt := by rw [times, h.lower x ht lt, flat]
  upper x _ ht le := by rw [times, h.upper x ht le, zero_mul]
  wander p hp := by rw [p.toPoint.tensor,h.wander p hp,zero_mul]

theorem Band.square (h : Band L 1 D a b) : Band L 1 (D ⊗ₒ D) a b where
  lower x _ ht lt := by rw [times, h.lower x ht lt, one_mul]
  upper x _ ht le := by rw [times, h.upper x ht le, zero_mul]
  wander p hp := by rw [p.toPoint.tensor,h.wander p hp,zero_mul]

theorem Parcel.normalize (h : Parcel L a b)
    (sizes : ∀ m, 0 ≤ m → ∃ X : B.R.N, r B X = m) :
    ∃ V D, FromOn V D ∧ V.rank = 1 ∧ IsTorsion D ∧ Band L 1 D a b := by
  obtain ⟨V,D,d,pos,_,k⟩ := h
  obtain ⟨X,hx⟩ := sizes _ (inv_nonneg.mpr pos.le)
  have one : V.rank * (L.wire X).rank = 1 := by
    rw [show (L.wire X).rank = V.rank⁻¹ from (L.wire_rank _).trans hx,mul_inv_cancel₀ pos.ne']
  exact ⟨V.tensor (L.wire X),_,d.tensor ⟨aid _,(Mor.IsIso.aid _).epic⟩,
    (L.H.rank_tensor ..).trans one,inferInstance,one ▸ k.weight (L.wire X)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch

