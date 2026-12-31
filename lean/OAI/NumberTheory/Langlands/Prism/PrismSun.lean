module

public import OAI.NumberTheory.Langlands.EN.SunMap.SunDefs
public import OAI.NumberTheory.Langlands.BTIntervalCompleteness
public import OAI.NumberTheory.Langlands.PrismScore
import OAI.NumberTheory.Langlands.SunJ
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# Specialization as a norm-preserving contraction
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Prism

open _root_.Filter

variable {L X : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [Lattice X] [Ranked X] [BT X] [MetricSpace X] [BTMetric X] [CompleteSpace X] [Zero X]
  (R : Prism L (0 : X))

/-- Specialization regarded as a sun map. -/
def asSun : EN.SunMap (Score2 L) X := by
  haveI := BTMetric.rankCC X
  exact {
    toFun := fun x => R.send x
    norm x := (dist_eq_d₂ ..).trans ((R.sends x.l2).d₂_base)
    dist_le x y := (dist_eq_d₂ ..).trans_le ((R.sends x.l2).d₂_le (R.sends y.l2))
  }

theorem J_eq_sun [CAT0 X] (x : Score2 L) (y : X) :
    R.J x y = R.asSun.J x y := by
  refine Tendsto.limUnder_eq (((R.asSun.dir x).tendsto_Q 0 y).neg.congr fun t => ?_)
  simp only [Tits.Q, EN.SunMap.dir_ray, Score2.dilate_eq,
    EN.SunMap.dir_speed]
  rw [← neg_div, neg_sub, dist_comm y, dist_eq_d₂ (R.asSun _) y]
  rfl

theorem continuous_send_sun : Continuous (fun x : Score2 L => R.send x) :=
  R.asSun.continuous

theorem continuous_J_sun [CAT0 X] :
    Continuous (fun p : Score2 L × X => R.J p.1 p.2) := by
  simp only [R.J_eq_sun]
  exact R.asSun.continuous_J continuous_fst continuous_snd

end OAI.NumberTheory.Langlands.Prism
