module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.CropTransfer
import OAI.NumberTheory.Langlands.LovaszConcave
import OAI.NumberTheory.Langlands.Degree.LovaszUSC
import OAI.NumberTheory.Langlands.RankedMoments

/-! Lovász superadditivity and bounded-domain USC give the low winding reserve input. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open Filter _root_.MeasureTheory
open scoped _root_.Topology

private theorem melt {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    {F G : Score L} {a b : ℝ} (h : F.InRange a b) (k : G.InRange a b) :
    F.d2 G ^ 2 ≤ (b-a) * F.d1 G := by
  rw [Score.d2_sq_eq_integral, Score.d1, ← integral_const_mul, ← Score.law_pairGrid]
  have x := F.realizes_fst G
  have y := F.realizes_snd G
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (((x.integrable h.l2.l1).sub (y.integrable k.l2.l1)).abs.const_mul _) ?_
  filter_upwards [(x.inRange_iff _ _).mp h, (y.inRange_iff _ _).mp k] with p hx hy
  change (p.1 - p.2)^2 ≤ (b-a) * |p.1 - p.2|
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [hx.1,hy.2],
    by linarith [hx.2,hy.1]⟩) (abs_nonneg _)

theorem sunshine : Sunshine := by
  intro L _ _ _ D
  refine ⟨fun h k => D.lovasz_superadd h k, ?_⟩
  intro a b c F G h k lim le
  let x : Score2 L := ⟨F,h.l2⟩
  let y : ℕ → Score2 L := fun n => ⟨G n,(k n).l2⟩
  have bound : Tendsto (fun n => (b-a) * (G n).d1 F) atTop (𝓝 0) := by
    simpa using lim.const_mul (b-a)
  have tend : Tendsto y atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    change Tendsto (fun n => (G n).d2 F) _ _ 
    refine squeeze_zero (fun n => Score.d2_nonneg (G n) F)
      (fun n => Real.le_sqrt_of_sq_le (melt (F := G n) (G := F) (k n) h)) ?_
    simpa using bound.sqrt
  refine le_trans (le_limsup_of_frequently_le' ?_)
    (D.limsup_lovasz_le_of_inRange (x := x) (f := y) k h tend)
  exact (Eventually.of_forall le).frequently

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
