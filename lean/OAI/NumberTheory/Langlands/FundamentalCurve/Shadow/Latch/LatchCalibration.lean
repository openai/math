module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch.LatchMeters
public import OAI.NumberTheory.Langlands.FundamentalCurve.Length
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.TransverseBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.GaugeIneq

/-! # Calibration band on an orbit -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch
open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}

variable [B.Valid] [T.Valid] [TotalOnKit B.R] [HaveResidual]
variable {L : T.Level}
open Tower.Level

private theorem elsewhere [SlopeKit B.R] {D : L.H.C} [IsTorsion D] {v}
    (hv : L.compactLength v D = L.H.deg D) :
    (∀ x : L.CompactPt, x.label ≠ v → x.point D = 0) ∧
    (∀ p : L.Pt, ¬ IsCompact (MulAction.orbit L.Z p) → p.toPoint D = 0) := by
  classical
  have nn w := (L.isBoundedSize_compactLength w).nonneg D
  constructor
  · intro x hx
    have le := ((L.summable_compactLength D).sum_le_tsum {x.label,v} (fun _ _ => nn _)).trans
      (L.tsum_compactLength_le _)
    rw [Finset.sum_insert (by simpa), Finset.sum_singleton,hv] at le
    exact L.compactLength_eq_zero_iff _ _ |>.mp (by linarith [nn x.label]) x rfl
  · intro p
    exact HaveResidual.vanish (le_antisymm
      (hv ▸ (L.summable_compactLength D).le_tsum v (fun _ _ => nn _))
      (L.tsum_compactLength_le _))

variable [SlopeTensor B.R]

public theorem calibration (L : T.Level) (v) {s t : ℝ} (hs : 0 < s) (ht : s < t) :
    let O := {x : L.CompactPt | x.label = v}
    Parcel L (O.indicator fun _ => s) (O.indicator fun _ => t) := by
  intro O
  obtain ⟨g,hg⟩ := L.tight v hs ht
  have hv : L.compactLength v g.U.quot = L.H.deg g.U.quot :=
    hg.spends.trans ((i L).deg_eq _)
  have on {x : L.CompactPt} (hx : x ∈ O) :
      g.Between (i L).toTMap x.eval s t := by
    obtain ⟨⟩ := (show x.label = v from hx)
    exact hg.between _
  obtain ⟨off,wander⟩ := elsewhere hv
  refine ⟨g.B,_,⟨g.U.proj,g.U.proj_epic⟩,g.pos,g.torsion,⟨?_,?_,wander⟩⟩
  · intro x u hu lt
    by_cases hx : x ∈ O
    · rw [Set.indicator_of_mem hx] at lt
      exact (on hx).slope_quot (i L).rank_eq hu lt
    · rw [Set.indicator_of_notMem hx] at lt; exact (hu.not_gt lt).elim
  · intro x u hu le
    by_cases hx : x ∈ O
    · rw [Set.indicator_of_mem hx] at le
      have z : x.slope g.U.quot t = 0 :=
        (x.eval.done_iff _ _).mp (on hx).upper
      exact le_antisymm ((anti x _ le).trans_eq z) (x.eval.slope_nonneg ..)
    · exact flat_zero x (off x hx) hu

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch

