module

public import OAI.Probability.Langlands.WeightedSep.Costs
import OAI.Probability.Langlands.WeightedSep.Game
import OAI.NumberTheory.Langlands.SeparationScale
import OAI.NumberTheory.Langlands.Score.Bounds

/-!
# Blending

Minimax via direct sums, and final correction to an exact half-cut by
blending in a small constant panel.
-/

namespace OAI.Probability.Langlands.WeightedSep

open NumberTheory.Langlands

open Score

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] [QLinear C]
  {I : Type} [Finite I] [Nonempty I] {E D : C}
  {F : Panel I E} {G : Panel I D} {ε : ℝ}

/-- Master equations for direct-sum blending. -/
private theorem blend (hf : Good ε F) (hg : G.InRange (-20) 20) :
    ∃ H : C, ∃ X : Panel I H,
      len C H = len C E + len C D ∧ X.InRange (-20) 20 ∧
      (∀ m, mass m X =
        len C E / len C H * mass m F + len C D / len C H * mass m G) ∧
      (∀ m, (view m X).switch ^ 2 =
        len C E / len C H * (view m F).switch ^ 2 +
          len C D / len C H * (view m G).switch ^ 2) ∧
      (∀ r : Test I, ∀ m, r.cost m X =
        len C E / len C H * r.cost m F + len C D / len C H * r.cost m G) := by
  let Y : Bool → C := Bool.rec D E
  let P : ∀ i, Panel I (Y i) := Bool.rec G F
  have pb : ∀ i, (P i).InRange (-20) 20 := Bool.rec hg hf.bound
  let Q (m : Mode) (i) := view m (P i)
  have hq (m i) : (Q m i).L2 := view_l2 m (Bounded.l2 ⟨_,_,pb i⟩)
  have w (m) : view m (mix P) = mix (Q m) := by
    unfold mix Q
    rw [view_map, view_direct]
  refine ⟨bipro Y, mix P, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Length.apply_bipro, Fintype.sum_bool]
  · unfold mix
    exact InRange.mapScore _ ((inRange_direct _).mpr pb)
  · intro m
    have z : mix (X := Y) (fun _ => 0) = (0 : Panel I _) := by
      rw [mix, direct_zero, RankHom.mapScore_zero]
    rw [mass, w, ← z, nd2_mix_sq (hq m) (fun _ => bounded_zero.l2), Fintype.sum_bool]
    rfl
  · intro m
    rw [w, switch_mix_sq (hq m), Fintype.sum_bool]
  · intro r m
    rw [Test.cost, w, replicate, tile_mix, moved2, MatIso.act_mix,
      nd2_mix_sq (fun i => (hq m i).tile _) (fun i => ((hq m i).tile _).act _),
      Fintype.sum_bool]
    rfl

private theorem mix_good (hf : Good ε F) (hg : Good ε G) :
    ∃ H : C, ∃ X : Panel I H,
      Good ε X ∧ len C H = len C E + len C D ∧
      ∀ r : Test I, ∀ m, len C H * r.cost m X =
        len C E * r.cost m F + len C D * r.cost m G := by
  obtain ⟨H, X, hl, hb, hm, hs, hc⟩ := blend hf hg.bound
  have hp : 0 < len C H := hl.symm ▸ add_pos hf.pos hg.pos
  let a := len C E / len C H
  let b := len C D / len C H
  have ha : 0 ≤ a := (div_pos hf.pos hp).le
  have hb' : 0 ≤ b := (div_pos hg.pos hp).le
  have hab : a + b = 1 := by rw [← add_div, ← hl, div_self hp.ne']
  refine ⟨H, X, ⟨hp, hb, ?_, ?_, ?_⟩, hl, ?_⟩
  · rw [hm]
    exact (add_le_add (mul_le_of_le_one_right ha hf.norm)
      (mul_le_of_le_one_right hb' hg.norm)).trans hab.le
  · rw [hm]
    simpa only [Metric.mem_closedBall, Real.dist_eq, smul_eq_mul] using
      convex_closedBall (1/2 : ℝ) ε
        (show mass .bit F ∈ _ from hf.fraction)
        (show mass .bit G ∈ _ from hg.fraction) ha hb' hab
  · intro m
    rw [hs]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (hf.strong m) ha)
      (mul_le_mul_of_nonneg_left (hg.strong m) hb'))
    rw [← add_mul, hab, one_mul]
  · intro r m
    rw [hc, mul_add, ← mul_assoc, mul_div_cancel₀ _ hp.ne',
      ← mul_assoc (len C H), mul_div_cancel₀ _ hp.ne']

/-- To meet all cost targets it suffices to meet slightly smaller
targets in nonnegative weighted average, for every such weight. -/
public theorem minimax {A : Type*} [Fintype A]
    (r : A → Test I) (m : A → Mode)
    {p q : A → ℝ} (hpq : ∀ i, p i < q i)
    (h : ∀ w : A → ℝ, (∀ i, 0 ≤ w i) → ∃ E : C, ∃ F : Panel I E, Good ε F ∧
      ∑ i, w i * ((r i).cost (m i) F - p i) ≤ 0) :
    ∃ E : C, ∃ F : Panel I E, Good ε F ∧ ∀ i, (r i).cost (m i) F ≤ q i := by
  let X := Σ E : C, {F : Panel I E // Good ε F}
  suffices ∃ x : X, ∀ i, (r i).cost (m i) x.2.val < q i by
    obtain ⟨x,hx⟩ := this
    exact ⟨_,_,x.2.property,fun i => (hx i).le⟩
  refine mixed_game (fun x => len C x.1) _ (fun x => x.2.property.pos) ?_ hpq ?_
  · intro x y
    obtain ⟨H,G,hg,hl,hc⟩ := mix_good x.2.property y.2.property
    exact ⟨⟨H,G,hg⟩, hl, fun _ => hc ..⟩
  · intro w hw
    obtain ⟨E,F,hf,hc⟩ := h w hw
    exact ⟨⟨E,F,hf⟩, hc⟩

omit [QLinear C] in
private theorem flat (he : 0 < len C E) (c : ℝ) (hc : c = 0 ∨ c = 1) :
    (constant c : Panel I E).InRange (-20) 20 ∧
      ∀ m, mass m (constant c : Panel I E) = c := by
  refine ⟨⟨constant_mono (by rcases hc with rfl|rfl <;> norm_num),
    constant_mono (by rcases hc with rfl|rfl <;> norm_num)⟩, ?_⟩
  have hp : rk (⊤ : Sb (copies I E)) ≠ 0 := by
    rw [Sb.rk_top, copies.len_eq]
    exact (mul_pos (Nat.cast_pos.mpr Nat.card_pos) he).ne'
  have w : view .bit (constant c : Panel I E) = constant c := by
    ext t
    rcases hc with rfl | rfl
    · simp [view]
    · simp [view]
      split_ifs <;> first | rfl | linarith
  have q : mass .bit (constant c : Panel I E) = c := by
    rw [mass_bit, gt_constant, nrk]
    rcases hc with rfl|rfl
    · simp
    · rw [ite_eq_left (by norm_num), div_self hp]
  rintro (_|_)
  · rwa [mass, w] at q
  · exact q

omit [Nonempty I] in
private theorem cost_constant (r : Test I) (m) (c : ℝ) :
    r.cost m (constant c : Panel I E) = 0 := by
  rw [Test.cost, moved2, replicate, ← view_tile, ← view_act]
  simp [tile, MatIso.act]

private theorem half_correct (sc : Scalable C) (hf : Good ε F) :
    ∃ H : C, ∃ X : Panel I H, Good (5*ε) X ∧ mass .bit X = 1/2 ∧
      ∀ r : Test I, ∀ m, r.cost m X ≤ r.cost m F := by
  let x := mass .bit F
  have hε := (abs_nonneg _).trans hf.fraction
  by_cases he : x = 1/2
  · exact ⟨_,_,hf.weaken (by linarith),he,fun _ _ => le_rfl⟩
  let d := 2 * |x - 1/2|
  have dp : 0 < d := mul_pos (by norm_num) (abs_pos.mpr (sub_ne_zero.mpr he))
  have dex : d ≤ 2*ε := mul_le_mul_of_nonneg_left hf.fraction (by norm_num)
  obtain ⟨c, c01, ce⟩ : ∃ c : ℝ, (c = 0 ∨ c = 1) ∧ x + d*c = (1+d)/2 := by
    dsimp [d]
    rcases le_total 0 (x-1/2) with h|h
    · rw [abs_of_nonneg h]
      exact ⟨0,.inl rfl, by ring⟩
    · rw [abs_of_nonpos h]
      exact ⟨1,.inr rfl, by ring⟩
  have c1 : c ≤ 1 := by rcases c01 with rfl|rfl <;> norm_num
  obtain ⟨f,hs⟩ := sc d dp
  have fl := hs.len_mul E
  have ep := hf.pos
  have fp : 0 < len C (f E) := fl.symm ▸ mul_pos dp ep
  obtain ⟨br,bm⟩ := flat (I := I) fp c c01
  obtain ⟨H, X, hl, hb, hm, sw, hc⟩ := blend hf br
  have hp : 0 < len C H := hl.symm ▸ add_pos ep fp
  let a := len C E / len C H
  let b := len C (f E) / len C H
  have ha : 0 ≤ a := (div_pos ep hp).le
  have hb' : 0 ≤ b := (div_pos fp hp).le
  have hab : a + b = 1 := by rw [← add_div, ← hl, div_self hp.ne']
  have a1 : a ≤ 1 := by linarith only [hab,hb']
  have db : b = a*d := by dsimp [b,a]; rw [fl]; ring
  have bd : b ≤ d := db.trans_le (mul_le_of_le_one_left dp.le a1)
  have hw : mass .bit X = 1/2 := by
    rw [hm,bm]
    change a*x + b*c = _
    rw [db] at hab ⊢
    linarith only [congrArg (a * ·) ce, hab]
  refine ⟨H, X, ⟨hp, hb, ?_, ?_, ?_⟩, hw, ?_⟩
  · rw [hm,bm]
    exact (add_le_add (mul_le_of_le_one_right ha hf.norm)
      (mul_le_of_le_one_right hb' c1)).trans hab.le
  · rw [hw, sub_self, abs_zero]
    positivity
  · intro m
    rw [sw]
    apply le_add_of_le_of_nonneg _ (mul_nonneg hb' (sq_nonneg _))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hf.strong m) ha)
    linarith only [mul_le_mul_of_nonneg_left ((sub_le_self _ hε).trans (target_le m)) hb',
      congrArg (· * (target m - ε)) hab, bd, dex]
  · intro r m
    rw [hc, cost_constant, mul_zero, add_zero]
    exact mul_le_of_le_one_left (sq_nonneg _) a1

/-- For scalable categories, correct exactly to a half-cut and
prescribe the length. Test costs only decrease. -/
public theorem Good.correct (hf : Good ε F) (sc : Scalable C) {t : ℝ} (ht : 0 < t) :
    ∃ D : C, ∃ X : Panel I D, Good (5*ε) X ∧ mass .bit X = 1/2 ∧ len C D = t ∧
      ∀ r : Test I, ∀ m, r.cost m X ≤ r.cost m F := by
  obtain ⟨H, G, hg, he, hc⟩ := half_correct sc hf
  have hp := div_pos ht hg.pos
  obtain ⟨f, hs⟩ := sc _ hp
  have fl : len C (f H) = t := by rw [hs.len_mul, div_mul_cancel₀ _ hg.pos.ne']
  have v (m) : view m (hs.array G) = hs.array (view m G) :=
    view_map _ _ (hs.arrayHom I H)
  have z : hs.array (0 : Panel I H) = 0 := (hs.arrayHom I H).mapScore_zero
  have b (m) : mass m (hs.array G) = mass m G := by
    rw [mass, v, ← z, hs.array_nd2 hp, mass]
  refine ⟨_, hs.array G, ⟨by rwa [fl], hg.bound.mapScore (hs.arrayHom I H),
    (b _).trans_le hg.norm, by rw [b]; exact hg.fraction, ?_⟩, (b _).trans he, fl, ?_⟩
  · intro m
    rw [v, hs.array_switch hp]
    exact hg.strong m
  · intro r m
    rw [Test.cost, v, ← hs.array_replicate, moved2, ← hs.array_act, hs.array_nd2 hp]
    exact hc r m

end OAI.Probability.Langlands.WeightedSep
