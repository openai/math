module

public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.Score.Score
import OAI.NumberTheory.Langlands.Score.Bounds

/-!
# Image added, preimage intersected

Levelwise operations on scored flags.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

namespace Score

variable {L M N : Type*}
  [CompleteLattice L] [Ranked L] [CutOK L] [MetricSpace L] [RankMetric L]
  [CompleteLattice M] [Ranked M] [CutOK M] [MetricSpace M] [RankMetric M]
  [CompleteLattice N] [Ranked N] [CutOK N] [MetricSpace N] [RankMetric N]

variable (f : L × M → N) (hm : Monotone f) (hc : Continuous f)
  (hb : f (⊥, ⊥) = ⊥) (ht : f (⊤, ⊤) = ⊤) (F : Score L) (G : Score M)

/-- Levelwise application of a continuous monotone binary operation. -/
def zipLevels (f : L × M → N) (hm : Monotone f) (hc : Continuous f)
    (hb : f (⊥, ⊥) = ⊥) (ht : f (⊤, ⊤) = ⊤) (F : Score L) (G : Score M) : Score N :=
  ofLimits (fun t => f (F.ge t, G.ge t))
    (fun _ _ h => hm ⟨F.ge_antitone h, G.ge_antitone h⟩)
    (fun t => (hc.tendsto _).comp ((F.tendsto_ge_left t).prodMk_nhds (G.tendsto_ge_left t)))
    (by rw [← ht]; exact (hc.tendsto _).comp (F.tendsto_ge_atBot.prodMk_nhds G.tendsto_ge_atBot))
    (by rw [← hb]; exact (hc.tendsto _).comp (F.tendsto_ge_atTop.prodMk_nhds G.tendsto_ge_atTop))

variable {f hm hc hb ht F G}

theorem gt_zipLevels (t : ℝ) :
    (zipLevels f hm hc hb ht F G).gt t = f (F.gt t, G.gt t) :=
  tendsto_nhds_unique ((zipLevels ..).tendsto_ge_right t)
    ((hc.tendsto _).comp ((F.tendsto_ge_right t).prodMk_nhds (G.tendsto_ge_right t)))

theorem zipLevels_constant (a : ℝ) :
    zipLevels f hm hc hb ht (constant a) (constant a) = constant a := by
  apply Score.ext
  funext t
  change f ((constant a).ge t, (constant a).ge t) = _
  simp only [ge_constant]
  split <;> assumption

theorem zipLevels_mono {F' G'} (hf : F ≤ F') (hg : G ≤ G') :
    zipLevels f hm hc hb ht F G ≤ zipLevels f hm hc hb ht F' G' :=
  fun t => hm ⟨hf t, hg t⟩

theorem bounded_zipLevels (hf : F.Bounded) (hg : G.Bounded) :
    (zipLevels f hm hc hb ht F G).Bounded := by
  obtain ⟨a, b, ha, hb'⟩ := hf
  obtain ⟨c, d, hc', hd⟩ := hg
  refine ⟨min a c, max b d, ?_, ?_⟩
  · rw [← zipLevels_constant (hm := hm) (hc := hc) (hb := hb) (ht := ht)]
    exact zipLevels_mono ((constant_mono (min_le_left ..)).trans ha)
      ((constant_mono (min_le_right ..)).trans hc')
  · rw [← zipLevels_constant (hm := hm) (hc := hc) (hb := hb) (ht := ht)]
    exact zipLevels_mono (hb'.trans (constant_mono (le_max_left ..)))
      (hd.trans (constant_mono (le_max_right ..)))

end Score

namespace Mor
open scoped RankMetric

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C]
variable {X Y : C} (f : Mor X Y)

/-- Image joined to a score. -/
def pushSup (F : Score (Sb X)) (G : Score (Sb Y)) : Score (Sb Y) :=
  Score.zipLevels (fun p => f.push p.1 ⊔ p.2)
    (fun _ _ h => sup_le_sup (f.push_mono h.1) h.2)
    ((f.continuous_push.comp continuous_fst).sup continuous_snd)
    (by simp) (by simp) F G

/-- Preimage met with a score. -/
def pullInf (F : Score (Sb X)) (G : Score (Sb Y)) : Score (Sb X) :=
  Score.zipLevels (fun p => p.1 ⊓ f.pull p.2)
    (fun _ _ h => inf_le_inf h.1 (f.pull_mono h.2))
    (continuous_fst.inf (f.continuous_pull.comp continuous_snd))
    (by simp) (by simp) F G

variable (F : Score (Sb X)) (G : Score (Sb Y)) (t : ℝ)

@[simp] theorem ge_pushSup : (f.pushSup F G).ge t = f.push (F.ge t) ⊔ G.ge t := rfl

@[simp] theorem ge_pullInf : (f.pullInf F G).ge t = F.ge t ⊓ f.pull (G.ge t) := rfl

@[simp] theorem gt_pushSup : (f.pushSup F G).gt t = f.push (F.gt t) ⊔ G.gt t :=
  Score.gt_zipLevels _

@[simp] theorem gt_pullInf : (f.pullInf F G).gt t = F.gt t ⊓ f.pull (G.gt t) :=
  Score.gt_zipLevels _

theorem pushSup_le (G') :
    f.pushSup F G ≤ G' ↔ (∀ t, f.push (F.ge t) ≤ G'.ge t) ∧ G ≤ G' := by
  change (∀ _, _ ≤ _) ↔ _
  simp only [ge_pushSup, sup_le_iff, forall_and]
  rfl

theorem le_pullInf (F') :
    F' ≤ f.pullInf F G ↔ F' ≤ F ∧ (∀ t, f.push (F'.ge t) ≤ G.ge t) := by
  change (∀ _, _ ≤ _) ↔ _
  simp only [ge_pullInf, le_inf_iff, push_le_iff, forall_and]
  rfl

variable {F G}

theorem bounded_pushSup (hf : F.Bounded) (hg : G.Bounded) :
    (f.pushSup F G).Bounded :=
  Score.bounded_zipLevels hf hg

theorem bounded_pullInf (hf : F.Bounded) (hg : G.Bounded) :
    (f.pullInf F G).Bounded :=
  Score.bounded_zipLevels hf hg

end Mor
end OAI.NumberTheory.Langlands
