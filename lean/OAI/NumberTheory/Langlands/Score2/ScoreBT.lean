module

public import OAI.NumberTheory.Langlands.ScoreSpace
public import OAI.NumberTheory.Langlands.BTDefs
public import OAI.Geometry.Langlands.BTCone.ConeDefs
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.Probability.Langlands.CallSquare

/-!
# Score space as BT cone
-/

noncomputable section

open MeasureTheory Set

namespace OAI.NumberTheory.Langlands.Score2

open Geometry.Langlands Probability.Langlands

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

public lemma strictMono_mean : StrictMono (fun F : Score2 L => F.mean) := by
  intro F G h
  exact lt_of_not_ge fun h' => h.ne (toScore_injective
    (Score.eq_of_le_of_mean_ge F.l2.l1 G.l2.l1 h.le h'))

public lemma mean_sup_add_mean_inf (F G : Score2 L) :
    (F ⊔ G).mean + (F ⊓ G).mean = F.mean + G.mean := by
  have rf := F.realizes_fst G.toScore
  have rg := F.realizes_snd G.toScore
  rw [toScore_sup,toScore_inf,(rf.sup rg).mean,(rf.inf rg).mean,rf.mean,rg.mean]
  have i := rf.integrable F.l2.l1
  have j := rg.integrable G.l2.l1
  erw [← integral_add (i.sup j) (i.inf j), ← integral_add i j]
  exact integral_congr_ae (.of_forall fun _ => max_add_min ..)

public instance : Ranked (Score2 L) where
  rk F := F.mean
  rk_strictMono := strictMono_mean
  rk_sup_add_rk_inf := mean_sup_add_mean_inf

public lemma rk_eq (F : Score2 L) : rk F = F.mean := rfl

section

variable {Ω : Type*} [Preorder Ω] [MeasurableSpace Ω] {D : Grid Ω L}
  {F G : Score2 L} {f g : Ω → ℝ}
  (rf : D.Realizes F.toScore f) (rg : D.Realizes G.toScore g)

include rf rg

lemma payoff (t : ℝ) :
    gap G (F.addConst t) = callPayoff (D.law.map fun w => g w - f w) t := by
  rw [callPayoff_map (X := fun w => g w - f w) (rg.meas.sub rf.meas).aemeasurable,
    gap, rk_eq, rk_eq,toScore_inf,toScore_addConst,rg.mean,(rg.inf (rf.addConst t)).mean]
  have j := rg.integrable G.l2.l1
  have i := rf.integrable F.l2.l1
  erw [← integral_sub j (j.inf (i.add (integrable_const t)))]
  refine integral_congr_ae (.of_forall fun w => ?_)
  change g w - min (g w) (f w + t) = max (g w - f w - t) 0
  rcases le_total (g w) (f w + t) with h|h
  · rw [min_eq_left h,max_eq_right (by linarith),sub_self]
  · rw [min_eq_right h,max_eq_left (by linarith)]
    ring

lemma pay_mem : MemLp id 2 (D.law.map fun w => g w - f w) :=
  (memLp_map_measure_iff measurable_id.aestronglyMeasurable
    (rg.meas.sub rf.meas).aemeasurable).mpr ((rg.memLp G.l2).sub (rf.memLp F.l2))

end

public lemma integrable_gap_shift (F G : Score2 L) :
    IntegrableOn (fun t => gap G (F.addConst t)) (Ici 0) := by
  have rf := F.realizes_fst G.toScore
  have rg := F.realizes_snd G.toScore
  simp only [payoff rf rg]
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact integrableOn_callPayoff (pay_mem rf rg) 0

public lemma addConst_zero (F : Score2 L) : F.addConst 0 = F :=
  toScore_injective F.toScore.addConst_zero

public lemma addConst_addConst (F : Score2 L) (s t) :
    (F.addConst s).addConst t = F.addConst (s+t) :=
  toScore_injective (F.toScore.addConst_addConst s t)

public lemma addConst_mono {F G : Score2 L} {s t} (h : F ≤ G) (hst : s ≤ t) :
    F.addConst s ≤ G.addConst t := by
  intro r
  rw [toScore_addConst,toScore_addConst,Score.ge_addConst,Score.ge_addConst]
  have e : F.toScore ≤ G.toScore := h
  exact (e _).trans (G.ge_antitone (by linarith))

public lemma mean_addConst (F : Score2 L) (t) :
    (F.addConst t).mean = F.mean + rk (⊤ : L) * t := by
  rw [toScore_addConst,Score.addConst_eq_add,Score.mean_add F.l2.l1
    (Score.bounded_constant _).l2.l1,Score.mean_constant]

public instance : BT (Score2 L) where
  mass := rk (⊤ : L)
  mass_nonneg := rk_nonneg _
  shift := addConst
  shift_zero := addConst_zero
  shift_shift := addConst_addConst
  shift_mono := addConst_mono
  rk_shift := mean_addConst
  integrable_gap := integrable_gap_shift

public lemma mass_eq : BT.mass (Score2 L) = rk (⊤ : L) := rfl

public lemma shift_eq (F : Score2 L) (t) : shift F t = F.addConst t := rfl

lemma distance (F G : Score2 L) : dist F G = d₂ F G := by
  have rg := F.realizes_snd G.toScore
  have rf := F.realizes_fst G.toScore
  let μ := (F.pairGrid G.toScore).law
  let w (p : ℝ × ℝ) := p.1 - p.2
  let ν := μ.map w
  have hw : Measurable w := by unfold w; fun_prop
  have hm : MemLp id 2 ν := pay_mem rg rf
  have hneg : ν.map Neg.neg = μ.map (fun p => p.2 - p.1) := by
    rw [Measure.map_map measurable_neg hw]
    simp [Function.comp_def,w]
  rw [dist_eq,rf.d2 rg,d₂]
  simp only [shift_eq,payoff rf rg,payoff rg rf,integral_Ici_eq_integral_Ioi]
  congr 1
  have he : ∫ x, x^2 ∂ν = ∫ p, (p.1-p.2)^2 ∂μ :=
    integral_map hw.aemeasurable (by fun_prop)
  rw [← he, integral_sq_eq_callPayoff hm,hneg]
  exact congrArg _ (add_comm _ _)

public instance : BTMetric (Score2 L) where
  dist_eq_d₂ := distance

public instance : BTCone (Score2 L) where
  dilate_mono t := by
    intro F G h
    rw [dilate_eq,dilate_eq]
    exact Score.scale_mono (show F.toScore ≤ G.toScore from h) t

end OAI.NumberTheory.Langlands.Score2
