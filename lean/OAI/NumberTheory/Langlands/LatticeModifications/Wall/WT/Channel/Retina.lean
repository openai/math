module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Broadcast
public import OAI.NumberTheory.Langlands.LatticeModifications.Matinee.Retrospect.Tender
import OAI.NumberTheory.Langlands.LatticeModifications.ScaleCurtain
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Bound

/-!
# Continuous weights in retrospect

Step-charge retrospective convergence plus the
estimate at the aperture price gives even full
polynomial retrospective convergence in a continuous broadcast.
-/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Channel

open Lab Film AG Space _root_.Filter Euler Ordnance _root_.Topology
open scoped CoeffNorm

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
  {σ τ : Type} [Finite σ] [Finite τ]
  {d : Dial S σ} {b : B.ChartBook τ} {f : Chord A σ B τ}
  [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
  [ReelBase R] [ReelLegend R]
  {i : R.I} {j : ℕ} {e : (S.profile i).Aux → ℕ}
  [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]
  [ChowPointAPI R.k] [ProperCancel (Space R.k)]
  {p : Freight (A.alcove d) b f}
  {I : Type} {u : Filter I} [u.NeBot] {G : I → Matinee b} {F : Matinee b}

/-- Convergence at the joint price: no pullback needed. -/
theorem retrospective (h : Channel p i j e)
    (C : Canvas A.D) (t : Matinee.Retrospect u G F) (z) :
    Tendsto (fun n => broadcast p i j e C (t.year n) z) u
      (𝓝 (broadcast p i j e C t.valid z)) := by
  induction z using WT.induction_inject C with
  | z => simp only [map_zero]; exact tendsto_const_nhds
  | add _ _ x y => simp only [map_add]; exact x.add y
  | smul _ _ x => simp only [map_smul]; exact x.const_smul _
  | g _ W y =>
    let g (n : I) y := broadcast p i j e C (t.year n) (MarkCH.inject C.rep W y)
    have bd (n y) : (g n y).totalDegree ≤ F.dim :=
      (broadcast_degree ..).trans_eq (t.dim n)
    rw [← runes (broadcast_degree (v := t.valid) ..)]
    refine tendsto_spool (.of_forall fun n => bd n y) fun l => ?_
    obtain ⟨U⟩ := h.compact.plans W
    obtain ⟨T,r,K,jt,pr,-,rt⟩ := h.compact.rate U
    obtain ⟨Z,m,s,bx⟩ := box_for (orthant τ) (rx f.width 1) r 0 l
    refine by_series C.embark_dense (h.continuous_rune C t.valid W 0 l)
      (g := fun n y => runeAt 0 l (g n y)) (by intros; simp [g]) ?_
      (((t.mass bx.ok).const_mul (rateCap T l.length F.dim r m s)).const_mul K) ?_ y
    · intro w
      refine tendsto_linear_degree (A := runeAt 0 l) (L := fun _ => runeAt 0 l)
        (.of_forall fun n => bd n _) ?_ (fun _ => tendsto_const_nhds)
      rw [h.step C t.valid W w]
      exact (t.redeem h.sb (h.sent _)).congr fun n => (h.step C (t.year n) W w).symm
    · intro n y
      simpa only [t.dim] using h.estimate C (t.year n) W U jt pr rt bx y

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Channel
