module

public import OAI.NumberTheory.RankCircuits.ScoreSector.Slice

/-! ## Sector restrictions -/

@[expose] public section
noncomputable section
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.RankCircuits.ScoreSector
variable {S S' I K X Y : Type} {W : Finset S → ℝ} {L : Layout S X} {M : Layout S Y}
  {w w' : X → ℝ} {T : X → K}

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open Trial
variable [Field K] {v : AbsoluteValue K ℝ} (P : Price W v) {U : Y → K} {u : Y → ℝ}

/-- Monotonicity for change of basis indices and pure multiplication,
charging scores and the absolute value of the multiplier on support. -/
lemma sector_le_of_pull_mul
    {f : Y → X} {g : Y → K}
    (hw : L.IsScore w) (hf : M.Local L f) (hg : M.Pure g)
    (he : ∀ y, U y = T (f y) * g y)
    (hi : ∀ y, U y ≠ 0 → u y + Real.log (v (g y)) ≤ w (f y)) :
    P.sector M u U ≤ P.sector L w T := by
  refine P.sector_le_of_hist fun t ht a ha => ?_
  have heq : t.read U = t.read g a • t.read (fun y => T (f y)) := by
    funext b
    rw [Pi.smul_apply, smul_eq_mul, ht.read_eq hg a b, mul_comm]
    simp only [Trial.read, he, Finset.prod_mul_distrib]
  have hp : t.read U ≠ 0 := fun e => ha (congrFun e _)
  obtain ⟨hc, hb⟩ : t.read g a ≠ 0 ∧ t.read (fun y => T (f y)) a ≠ 0 := by
    rwa [heq, Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff] at ha

  have heprice :
      P.real t.M (t.read U) =
      Real.log (v (t.read g a)) + P.real t.M (t.read (fun y => T (f y))) := by
    apply WithBot.coe_eq_coe.mp
    rw [← P.val_eq_real _ hp, heq, P.val_smul, logBot, ite_eq_right ((map_ne_zero v).mpr hc),
      P.val_eq_real _ (fun e => hb (congrFun e _)), WithBot.coe_add]
  refine le_trans (EReal.coe_le_coe_iff.mpr ?_)
    (P.payoff_le_sector ((ht.push hf).flat hw) (t := t.push hf) (a := a) hb)
  unfold payoff
  refine div_le_div_of_nonneg_right ?_ t.cast_len_pos.le
  rw [heprice, add_comm (Real.log _), add_assoc, add_comm (Real.log _)]
  refine add_le_add le_rfl ?_
  unfold score
  rw [Trial.read, map_prod, Real.log_prod, ← Finset.sum_add_distrib]
  · exact Finset.sum_le_sum fun _ _ => hi _ (read_ne_zero_iff.mp ha _)
  · exact fun _ _ => (map_ne_zero v).mpr (read_ne_zero_iff.mp hc _)

lemma sector_score_mono (hw : L.IsScore w) (hi : ∀ x, T x ≠ 0 → w' x ≤ w x) :
    P.sector L w' T ≤ P.sector L w T :=
  P.sector_le_of_pull_mul hw L.local_id (L.pure_const 1) (by simp) (by simpa)

lemma sector_score_congr (hw : L.IsScore w) (hw' : L.IsScore w')
    (hi : ∀ x, T x ≠ 0 → w x = w' x) :
    P.sector L w T = P.sector L w' T :=
  le_antisymm (P.sector_score_mono hw' (fun _ h => (hi _ h).le))
    (P.sector_score_mono hw (fun _ h => (hi _ h).ge))

lemma sector_ne_top [Finite X] (L : Layout S X) (w : X → ℝ) (T : X → K) :
    P.sector L w T ≠ ⊤ := by
  by_cases h : T = 0
  · rw [h, sector_zero_tensor]; exact bot_ne_top
  obtain ⟨c, hc⟩ := (Set.finite_range w).bddAbove
  have hh := P.sector_score_mono (w' := w) (T := T) (Layout.IsScore.const L c)
    (fun x _ => hc ⟨x,rfl⟩)
  rw [P.sector_const_score L _ h] at hh
  exact (hh.trans_lt (EReal.coe_lt_top _)).ne

/-- Leading-degree degeneration (lowest, at degree zero). -/
lemma sector_le_deg_zero {d : X → ℝ} (hd : L.IsScore d) (w : X → ℝ) {U : X → K}
    (hneg : ∀ x, d x < 0 → T x = 0)
    (hzero : ∀ x, d x = 0 → U x = T x)
    (hoff : ∀ x, U x ≠ 0 → d x = 0) :
    P.sector L w U ≤ P.sector L w T := by
  refine P.sector_le_of_hist_flat fun t ht hw a ha => ?_
  have he : t.read U = t.read T := by
    funext b
    by_cases h : ∀ i, d (t.word b i) = 0
    · exact Finset.prod_congr rfl fun i _ => hzero _ (h i)
    have hU : t.read U b = 0 := by
      by_contra g
      exact h (fun _ => hoff _ (read_ne_zero_iff.mp g _))
    rw [hU]
    symm
    by_contra g

    have hsum : t.score d b = 0 := by
      rw [ht.flat hd b a]
      exact Finset.sum_eq_zero fun _ _ => hoff _ (read_ne_zero_iff.mp ha _)
    rw [score, Finset.sum_eq_zero_iff_of_nonneg] at hsum
    · exact h (fun _ => hsum _ (Finset.mem_univ _))
    · exact fun i _ => le_of_not_gt fun hn => read_ne_zero_iff.mp g i (hneg _ hn)
  rw [payoff, he]
  exact P.payoff_le_sector hw (he ▸ ha)

section

private def expandTrial [Finite Y] (t : Trial L) (M : Layout S Y) : Trial (L.prod M) where
  I := t.I
  A := t.A × (t.I → Y)
  M := t.M.prod (Layout.pi fun _ => M)
  word ay i := (t.word ay.1 i, ay.2 i)
  loc i s _ _ h := ⟨t.loc i s h.1, h.2 i⟩

lemma sector_le_of_contract [Fintype Y] (L : Layout S X) (M : Layout S Y) (w : X → ℝ)
    {D : X × Y → K} (he : ∀ x, T x = ∑ y, D (x,y)) :
    P.sector L w T ≤ P.sector (L.prod M) (fun z => w z.1) D := by
  refine P.sector_le fun t ht a ha => ?_
  let r := expandTrial t M
  have hp : P.val t.M (t.read T) ≤ P.val r.M (r.read D) := by
    have heq : t.read T = fun a => ∑ y : t.I → Y, r.read D (a,y) := by
      funext a
      rw [Trial.read]
      simp_rw [he]
      exact Fintype.prod_sum _
    rw [heq]
    exact P.val_contract_le t.M (Layout.pi fun _ => M) _
  rw [P.val_eq_real _ (fun h => ha (congrFun h a))] at hp
  have hne : r.read D ≠ 0 := fun h => by simp [h] at hp
  obtain ⟨b, hb⟩ := Function.ne_iff.mp hne
  have hr : r.Flat (fun z => w z.1) := fun _ _ => ht _ _
  refine le_trans (EReal.coe_le_coe_iff.mpr ?_) (P.payoff_le_sector hr hb)
  rw [P.val_eq_real _ hne, WithBot.coe_le_coe] at hp
  exact div_le_div_of_nonneg_right (add_le_add hp (ht a b.1).le) t.cast_len_pos.le

end

/-- Scored analogue of `val_le_of_pull_contract`. -/
lemma sector_le_of_pull_contract {Z : Type} [Fintype Z]
    (N : Layout S Z) (f : Y × Z → X) (g : Y × Z → K)
    (hw : L.IsScore w) (hf : (M.prod N).Local L f) (hg : (M.prod N).Pure g)
    (he : ∀ y, U y = ∑ z, T (f (y,z)) * g (y,z))
    (hi : ∀ i, T (f i) ≠ 0 → g i ≠ 0 → u i.1 + Real.log (v (g i)) ≤ w (f i)) :
    P.sector M u U ≤ P.sector L w T :=
  (P.sector_le_of_contract M N u (D := fun i => T (f i) * g i) he).trans
    (P.sector_le_of_pull_mul hw hf hg (fun _ => rfl) (fun i h =>
      hi i (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)))

lemma sector_le_of_pull_contract' {Z : Type} [Fintype Z]
    (N : Layout S Z) (f : Y × Z → X) (g : Y × Z → K) (c : ℝ)
    (hw : L.IsScore w) (hf : (M.prod N).Local L f) (hg : (M.prod N).Pure g)
    (he : ∀ y, U y = ∑ z, T (f (y,z)) * g (y,z))
    (hi : ∀ i, T (f i) ≠ 0 → g i ≠ 0 → u i.1 + Real.log (v (g i)) ≤ w (f i) + c) :
    P.sector M u U ≤ P.sector L w T + c := by
  rw [← P.sector_add_const]
  exact P.sector_le_of_pull_contract N f g (hw.add (.const L c)) hf hg he hi

lemma sector_mono_kernel [Fintype X] {g : X × Y → K}
    (hw : L.IsScore w) (hg : (L.prod M).Pure g)
    (he : ∀ y, U y = ∑ x, T x * g (x,y))
    (hi : ∀ x y, T x ≠ 0 → g (x,y) ≠ 0 → u y + Real.log (v (g (x,y))) ≤ w x) :
    P.sector M u U ≤ P.sector L w T :=
  P.sector_le_of_pull_contract L Prod.snd (fun z => g (z.2,z.1)) hw (M.local_snd L)
    (hg.pull ((M.local_snd L).prod (M.local_fst L))) he (fun _ => hi _ _)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
