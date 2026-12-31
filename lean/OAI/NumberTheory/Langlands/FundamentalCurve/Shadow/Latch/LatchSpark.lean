module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch.LatchCalibration
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch.LatchSeparator
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.FundamentalCurve.PointBasic

/-! # Parcel with a small spike -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch
open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}

variable {L : T.Level} [SlopeTensor B.R]

open Transverse Tower.Level

omit [SlopeTensor B.R] in
theorem rank_tensor (V W : L.H.Bundle) :
    (V.tensor W).rank = V.rank * W.rank :=
  L.H.rank_tensor _ _

private theorem meet [L.CompactLaws] {C O U : Set L.CompactPt} {s t}
    (sub : C ⊆ O)
    {V : L.H.Bundle} {E} (e : FromOn V E) (pos : 0 < V.rank)
    (hi : ∀ x ∈ C, V.rank ≤ x.slope E s)
    (lo : ∀ x ∈ O \ U, x.point E = 0)
    (par : Parcel L (O.indicator fun _ => s) (O.indicator fun _ => t)) :
    Parcel L (C.indicator fun _ => s) (U.indicator fun _ => t) := by
  obtain ⟨W,D,d,wp,_,k⟩ := par
  refine ⟨V.tensor W,E ⊗ₒ D,e.tensor d,?_,inferInstance,⟨?_,?_,?_⟩⟩
  · rw [rank_tensor]
    exact mul_pos pos wp
  · intro x u hu lt
    have hx : x ∈ C := by
      by_contra n
      rw [Set.indicator_of_notMem n] at lt; exact hu.not_gt lt
    rw [Set.indicator_of_mem hx] at lt
    rw [times,rank_tensor,k.lower x hu (by simpa [sub hx] using lt)]
    rw [le_antisymm (less x e u) ((hi x hx).trans (anti x E lt.le))]
  · intro x u hu le
    rw [times]
    by_cases hx : x ∈ O
    · by_cases hx' : x ∈ U
      · rw [Set.indicator_of_mem hx'] at le
        rw [k.upper x hu (by simpa [hx] using le),mul_zero]
      · rw [flat_zero x (lo x ⟨hx,hx'⟩) hu,zero_mul]
    · rw [k.upper x hu (by simpa [hx]),mul_zero]
  · intro p hp
    rw [p.toPoint.tensor,k.wander p hp,mul_zero]

theorem spark [B.Valid] [T.Valid] [TotalOnKit B.R] [HaveResidual] [EvalPointKit B.R]
    (co : L.Compress)
    (h : Strong (fun U : B.R.N.op => r B U.unop))
    (k : L.D.Structured)
    {C U : Set L.CompactPt} {v}
    (c : IsCompact C) (op : IsOpen U) (sub : C ⊆ U)
    (hv : ∀ x ∈ C, x.label = v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℝ, 0 < s → s < t → s ≤ δ →
      Parcel L (C.indicator fun _ => s) (U.indicator fun _ => t) := by
  obtain ⟨V,E,e,pos,⟨δ,hδ,hi⟩,lo⟩ :=
    separator co h k c hv ((CompactPt.isCompact_label v).diff op)
      (Set.disjoint_left.mpr fun _ hx hh => hh.2 (sub hx))
  exact ⟨δ,hδ,fun s t hs ht le =>
    meet hv e pos (fun x hx => (hi x hx).trans (anti x E le)) lo (calibration L v hs ht)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch

