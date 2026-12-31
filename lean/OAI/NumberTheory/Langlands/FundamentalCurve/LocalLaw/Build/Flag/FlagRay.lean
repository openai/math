module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Regular
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# A flag ray and both cut formulas
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open Set

namespace Flag
variable {A : Ground} {x y : Flag A}

/-- x + r y, negative r treated as zero. -/
def ray (x y : Flag A) (r : ℝ) : Flag A :=
  ⟨_, x.bounded.add (y.bounded.scale r)⟩

theorem ray_on {Ω : Type} [Preorder Ω] [MeasurableSpace Ω] {G : Grid Ω A.L} {f g : Ω → ℝ}
    (hx : G.Realizes x.score f) (hy : G.Realizes y.score g) {r} (hr : 0 ≤ r) :
    G.Realizes (ray x y r).score (fun u => f u + r*g u) :=
  hx.add (hy.scale hr)

variable (x y)

theorem rank_ray {r} (hr : 0 ≤ r) :
    rk (ray x y r) = rk x + r*rk y := by
  simp only [rank,ray]
  rw [Score.mean_add x.l1 (y.bounded.scale _).l2.l1, Score.mean_scale _ hr]
  ring

theorem ray_le {z : Flag A} (h : ∀ s t, x.cut s ⊓ y.cut t ≤ z.cut (s+t)) :
    ray x y 1 ≤ z := by
  apply le_iff.mpr
  intro u
  refine z.regular.at_le fun v hv => ?_
  unfold cut ray
  simp only [Score.scale_one]
  apply ((x.score+y.score).ge_le_gt (neg_lt_neg hv)).trans
  rw [Score.gt_add]
  refine iSup₂_le fun p hp => ?_
  have k := h (-p.1) (-p.2)
  simp only [cut,neg_neg] at k
  exact k.trans (z.mono (by linarith))


@[simp] theorem ray_zero : ray x y 0 = x := Flag.ext (by simp [ray])

theorem ray_add {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ray x y (a+b) = ray (ray x y a) y b :=
  let u := x.score.realizes_fst y.score
  let v := x.score.realizes_snd y.score
  Flag.ext ((ray_on u v (add_nonneg ha hb)).eq_of
    (ray_on (ray_on u v ha) v hb) (fun _ => by ring))

theorem ray_blend (p : Fraction) {a b c} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (e : c = (1-p.val)*a + p.val*b) :
    blend p (ray x y a) (ray x y b) = ray x y c :=
  let u := x.score.realizes_fst y.score
  let v := x.score.realizes_snd y.score
  Flag.ext ((mix_on (ray_on u v ha) (ray_on u v hb) p).eq_of
    (ray_on u v hc) (fun _ => by rw [e]; ring))

theorem ray_short (p : Fraction) :
    ray x y p.val = blend p x (ray x y 1) := by
  simpa using (x.ray_blend y p le_rfl zero_le_one p.property.1.le (by ring)).symm

theorem ray_cut {r} (hr : 0 ≤ r) (t) :
    (ray x y r).cut t = ⨅ c : ℝ, x.cut (t-r*c) ⊔ y.cut c := by
  let G := x.score.pairGrid y.score
  have u := x.score.realizes_fst y.score
  have v := x.score.realizes_snd y.score
  have z := ray_on u v hr
  let E (c : ℝ) : Set (ℝ × ℝ) := {p | -(t-r*c) ≤ p.1} ∪ {p | -c ≤ p.2}
  have he (c) : UpperEvent (E c) := (u.event_ge _).union (v.event_ge _)
  have k (c) : G.cut (E c) = x.cut (t-r*c) ⊔ y.cut c := by
    unfold E G
    rw [Grid.cut_union _ (u.event_ge _) (v.event_ge _), u.cut_ge, v.cut_ge]
    rfl
  have sub (c) : {p : ℝ × ℝ | -t ≤ p.1 + r*p.2} ⊆ E c := by
    intro p hp
    change -t ≤ _ at hp
    by_cases h : -c ≤ p.2
    · exact .inr h
    left
    change -(t-r*c) ≤ p.1
    linarith only [hp,mul_le_mul_of_nonneg_left (not_le.mp h).le hr]
  have inter : {p : ℝ × ℝ | -t ≤ p.1 + r*p.2} = ⋂ q : ℚ, E q := by
    apply Subset.antisymm (subset_iInter fun q : ℚ => sub q)
    intro p hp
    have g (q : ℚ) (hq : (q : ℝ) < -p.2) : -(t-r*q) ≤ p.1 :=
      (show _ ∨ -(q : ℝ) ≤ p.2 from mem_iInter.mp hp q).resolve_right (by linarith)
    change -t ≤ _
    by_contra! h
    rcases hr.eq_or_lt with e|hr
    · obtain ⟨q,hq⟩ := exists_rat_lt (-p.2)
      have b := g q hq
      rw [← e] at h b
      linarith
    obtain ⟨q,a,b⟩ := exists_rat_btwn (show (t+p.1)/r < -p.2 by
      apply (div_lt_iff₀ hr).mpr; linarith)
    linarith only [(div_lt_iff₀ hr).mp a,g q b]
  rw [cut,← z.cut_ge]
  apply le_antisymm
  · exact le_iInf fun c => (G.cut_mono (z.event_ge _) (he c) (sub c)).trans_eq (k c)
  · rw [inter,Grid.cut_iInter _ (fun q => he (q : ℚ))]
    exact le_iInf fun q => (iInf_le _ (q : ℝ)).trans_eq (k q).symm

theorem ray_cut_nonneg {r} (hr : 0 ≤ r) (hy : y.cut 0 = ⊥) (t) :
    (ray x y r).cut t = ⨅ c : Set.Ici (0:ℝ), x.cut (t-r*c.val) ⊔ y.cut c.val := by
  rw [x.ray_cut y hr]
  refine le_antisymm (le_iInf fun c => iInf_le _ c.val) (le_iInf fun c => ?_)
  rcases le_total 0 c with h|h
  · exact iInf_le_of_le (⟨c,h⟩ : Set.Ici (0:ℝ)) le_rfl
  · refine iInf_le_of_le (⟨0,self_mem_Ici⟩ : Set.Ici (0:ℝ)) ?_
    simp only [hy,sup_bot_eq,mul_zero,sub_zero]
    have m : t ≤ t-r*c := by linarith [mul_nonpos_of_nonneg_of_nonpos hr h]
    exact (x.mono m).trans le_sup_left

end Flag
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
