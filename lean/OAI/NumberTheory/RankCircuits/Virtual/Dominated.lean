module

public import OAI.NumberTheory.RankCircuits.Virtual.Split
public import OAI.NumberTheory.RankCircuits.Momentum.Absolute

/-!
# Pay at most the limiting excess
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip MeasureTheory Momentum

variable {F : Frame S}

/-- DCT upper bound with small-momentum protection. -/
lemma upper_integral {I : Type*} {l : Filter I} [l.IsCountablyGenerated]
    {f : I → F.M → ℝ} {g : F.M → ℝ}
    (hg : Integrable g (Λ F.M)) (g0 : ∀ k, 0 ≤ g k) (cf : ∀ i, Continuous (f i))
    {C : ℝ} (upper : ∀ᶠ i in l, ∀ k, f i k ≤ C)
    (zero : ∀ᶠ p in l ×ˢ 𝓝 (0 : F.M), f p.1 p.2 ≤ 0)
    (excess : ∀ᵐ k ∂(Λ F.M), ∀ r > g k, ∀ᶠ i in l, f i k < r)
    {b} (hb : (∫ k, g k ∂Λ F.M) < b) :
    ∀ᶠ i in l, (∫ k, max 0 (f i k) ∂Λ F.M) ≤ b := by
  obtain ⟨p,hp,q,hq,h⟩ := eventually_prod_iff.mp zero
  obtain ⟨s,hs,hball⟩ := Metric.eventually_nhds_iff.mp hq
  let U := {k : F.M | s/2 < ‖k‖}
  let bound := fun k => g k + U.indicator (fun _ => |C|) k
  have ib : Integrable bound (Λ F.M) :=
    hg.add ((integrable_indicator_iff (measurableSet_lt measurable_const measurable_norm)).mpr
      (integrableOn_const (Λ_tail_lt_top _ (half_pos hs)).ne))
  let w := fun i k => max (g k) (f i k)
  have meas (i) : AEStronglyMeasurable (w i) (Λ F.M) :=
    hg.1.sup (cf i).aestronglyMeasurable
  have bd : ∀ᶠ i in l, ∀ᵐ k ∂Λ F.M, ‖w i k‖ ≤ bound k := by
    filter_upwards [hp, upper] with i hi hu
    apply Eventually.of_forall; intro k
    unfold w bound
    by_cases hk : k ∈ U
    · rw [indicator_of_mem hk]; cash [hu k,g0 k]
    · rw [indicator_of_notMem hk]
      have hk' : dist k 0 < s := by
        rw [dist_zero_right]; exact (le_of_not_gt hk).trans_lt (half_lt_self hs)
      have hz : f i k ≤ 0 := h hi (hball hk')
      cash [g0 k]
  have lim : ∀ᵐ k ∂Λ F.M, Tendsto (fun i => w i k) l (𝓝 (g k)) := excess.mono fun k hx =>
    tendsto_order.2 ⟨fun _ hr => Eventually.of_forall fun _ => hr.trans_le (le_max_left ..),
      fun _ hr => (hx _ hr).mono fun _ hi => max_lt hr hi⟩

  have tend := tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall meas) bd ib lim
  filter_upwards [bd,tend.eventually (ge_mem_nhds hb)] with i hi hle
  exact le_trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => le_max_left ..)
    (ib.mono' (meas i) hi) (Eventually.of_forall fun k => max_le_max (g0 k) le_rfl)) hle

lemma wall_null {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {u : E} (hu : u ≠ 0) (b : ℝ) :
    ∀ᵐ k ∂Λ E, ⟪u,k⟫ ≠ b := by
  let wall : AffineSubspace ℝ E := ⟨{k | ⟪u,k⟫ = b}, by
    intro c x y z hx hy hz
    simp only [mem_ofPred_eq,vsub_eq_sub,vadd_eq_add] at *
    rw [inner_add_right,inner_smul_right,inner_sub_right,hx,hy,hz]
    ring⟩
  rw [ae_iff]
  simp only [ne_eq,not_not]
  refine ac_Λ E (Measure.addHaar_affineSubspace _ wall ?_)
  intro h
  have he (k : E) : ⟪u,k⟫ = b := show k ∈ wall from by rw [h]; trivial
  exact hu (inner_self_eq_zero.mp (by rw [he,← he 0,inner_zero_right]))

lemma clean (s : Gates F) :
    ∀ᵐ k ∂Λ F.M, ∀ f ∈ s, ⟪f.u,k⟫ ≠ f.b :=
  (ae_ball_iff s.countable_toSet).mpr fun f _ => wall_null f.ne f.b

lemma escapes (f : Fence F) (x a : ℝ) {k : F.M} (hk : f.b < ⟪f.u,k⟫) :
    Tendsto (fun p : ℕ × F.M => (f.line x a p.1).profile p.2) (atTop ×ˢ 𝓝 k) atTop := by
  simp only [Fence.line_profile]
  have acont : Continuous fun k : F.M => a + x*k.fst := by fun_prop
  have bcont : Continuous fun k : F.M => ⟪f.u,k⟫ - f.b := by fun_prop
  exact ((acont.tendsto k).comp tendsto_snd).add_atTop
    ((tendsto_natCast_atTop_atTop.comp tendsto_fst).atTop_mul_pos (sub_pos.mpr hk)
      ((bcont.tendsto k).comp tendsto_snd))

abbrev Limits := (atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)

/-- Viable local budget `r` for excess at momentum k. Either justified
strictly by one fixed tap or a steep fence exploding. -/
def Witness (s : Gates F) (t : Finset (Pair F.M)) (p : Pair F.M) (k : F.M) (r : ℝ) :=
  (∃ q ∈ t, p.profile k - r < q.profile k) ∨ (∃ f ∈ s, f.b < ⟪f.u,k⟫)

def flat {X : Type} (q : Pair X) : Line X := fun _ => q

variable {s : Gates F} {t : Finset (Pair F.M)} {p : Pair F.M}

/-- The old books selected for strict chip calls suffice. -/
lemma Witness.eventually {k r} (w : Witness s t p k r)
    {A : ℕ → ℕ → Book F.M}
    (fixed : ∀ q ∈ t, ∀ m n k, q.profile k - 2*slack m ≤ (A m n).profile k)
    (steep : ∀ f ∈ s, ∃ x a, ∀ m n k,
      (f.line x a n).profile k - slack m ≤ (A m n).profile k) :
    ∀ᶠ j in Limits ×ˢ 𝓝 k, p.profile j.2 - (A j.1.1 j.1.2).profile j.2 < r := by
  let l := Limits ×ˢ 𝓝 k
  have e : Tendsto (fun j => slack j.1.1) l (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_fst.comp tendsto_fst)
  have g (u : Pair F.M) : Tendsto (fun j => u.profile j.2) l (𝓝 (u.profile k)) :=
    ((pair_cont u).tendsto k).comp tendsto_snd
  rcases w with ⟨q,hq,h⟩ | ⟨f,hf,h⟩
  · have ht := ((g p).sub (g q)).add (e.const_mul 2)
    exact (ht.eventually (gt_mem_nhds (a := r) (by cash))).mono fun j hj => by
      change p.profile j.2 - q.profile j.2 + 2*slack j.1.1 < r at hj
      cash [fixed q hq j.1.1 j.1.2 j.2]
  · obtain ⟨x,a,ha⟩ := steep f hf
    have inj : Tendsto (fun j => (j.1.2,j.2)) l (atTop ×ˢ 𝓝 k) :=
      (tendsto_snd.comp tendsto_fst).prodMk tendsto_snd
    have he := (escapes f x a h).comp inj
    have ht := he.atTop_add (((g p).add e).neg)
    exact (ht.eventually (eventually_gt_atTop (-r))).mono fun j hj => by
      dsimp at hj
      cash [ha j.1.1 j.1.2 j.2]

lemma witness_limit {g : F.M → ℝ} (hg : Integrable g (Λ F.M)) (g0 : ∀ k, 0 ≤ g k)
    (w : Witness s t p 0 0)
    (point : ∀ᵐ k ∂Λ F.M, ∀ r > g k, Witness s t p k r)
    {A : ℕ → ℕ → Book F.M}
    (fixed : ∀ q ∈ t, ∀ m n k, q.profile k - 2*slack m ≤ (A m n).profile k)
    (steep : ∀ f ∈ s, ∃ x a, ∀ m n k,
      (f.line x a n).profile k - slack m ≤ (A m n).profile k)
    (same : ∃ q ∈ t, q.site = p.site)
    {b} (hb : (∫ k, g k ∂Λ F.M) < b) :
    ∃ m, ∀ᶠ n in atTop,
      p.score < (A m n).row.score ∧ tapBill F (A m n) p ≤ b := by
  let f (i : ℕ × ℕ) k := p.profile k - (A i.1 i.2).profile k
  have zero := w.eventually fixed steep
  have at_fixed (k : F.M) : Tendsto (fun i => (i,k)) Limits (Limits ×ˢ 𝓝 k) :=
    tendsto_id.prodMk tendsto_const_nhds
  have price : ∀ᶠ i in Limits, tapBill F (A i.1 i.2) p ≤ b := by
    obtain ⟨q,hq,h⟩ := same
    refine upper_integral (f := f) hg g0 (fun i => (pair_cont p).sub (book_cont _))
      (C := p.score - q.score + 2) ?_ (zero.mono fun _ h => h.le) ?_ hb

    · refine Eventually.of_forall fun i k => ?_
      have e := fixed q hq i.1 i.2 k
      simp only [f,Pair.profile,h,slack] at e ⊢
      cash
    · exact point.mono fun k hk r hr => by
        have := (at_fixed k).eventually ((hk _ hr).eventually fixed steep)
        exact this
  have low := (at_fixed 0).eventually zero
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := eventually_prod_iff.mp (price.and low)
  obtain ⟨m,hm⟩ := h₂.exists
  refine ⟨m, h₄.mono fun n hn => ?_⟩
  obtain ⟨pr,lo⟩ := h₅ hm hn
  refine ⟨lt_of_lt_of_le (b := (A m n).profile 0) ?_ ?_, pr⟩
  · have : p.profile 0 < (A m n).profile 0 := sub_neg.mp lo
    rwa [Pair.profile,inner_zero_right,add_zero] at this
  · unfold Book.profile
    exact Finset.sup'_le _ _ fun _ h => by rw [Pair.profile,inner_zero_right,add_zero]; exact score_le h


namespace World

variable {K α : Type} [Field K] [Finite α] [Nonempty α] {v : K →+* L} {W : World S v α}
    {z : Sig S L α}

/-- Weak fixed tap. -/
def Weak (W : World S v α) (z : Sig S L α) (x : S.Site) (a : ℝ) :=
  ∀ b < a, W.Tap z (rod x b)

lemma Tap.weak {x a} (h : W.Tap z (rod x a)) : W.Weak z x a :=
  fun _ hb => h.lower hb.le

lemma Eval.weak {x} (h : W.Eval x z) {a}
    (g : ‖W.val x z‖ ≤ exp (-a)) : W.Weak z (S.core x) a :=
  fun _ hb => h.tap (g.trans_lt (Real.exp_lt_exp.mpr (neg_lt_neg hb)))

lemma Guard.collect (h : W.Guard z s) :
    ∃ T : Lines F, W.Tapped F z T ∧ ∀ f ∈ s, ∃ x a, f.line x a ∈ T := by
  choose x a hx using h
  refine ⟨s.attach.image (fun f => f.val.line (x _ f.property) (a _ f.property)), ?_, ?_⟩
  · intro p hp; obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hp
    exact hx _ _
  · intro f hf; exact ⟨_,_, Finset.mem_image_of_mem _ (s.mem_attach ⟨f,hf⟩)⟩

lemma Guard.buy (h : W.Guard z s)
    (tap : ∀ q ∈ t, W.Weak z (F.site q.site) q.score)
    (same : ∃ q ∈ t, q.site = p.site)
    {g : F.M → ℝ} (hg : Integrable g (Λ F.M)) (g0 : ∀ k, 0 ≤ g k)
    (w : Witness s t p 0 0)
    (point : ∀ᵐ k ∂Λ F.M, ∀ r > g k, Witness s t p k r) :
    W.Can (∫ k, g k ∂Λ F.M) (Lit z (plot F (flat p))) := by
  obtain ⟨T,hT,steep⟩ := h.collect
  let test (m) (q : Pair F.M) := flat (bump (-slack m) q)
  let V m := T ∪ t.image (test m)
  have vt {q} (hq : q ∈ t) m : test m q ∈ V m :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq)
  have tapped m : W.Tapped F z (V m) := by
    refine tapped_union.mpr ⟨hT,?_⟩
    intro p hp; obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact tap q hq (q.score + -slack m) (by cash [slack_pos m])
  obtain ⟨o,ho,eq⟩ := same
  have ne m n : (level (V m) n).Nonempty := ⟨_,to_level (vt ho m) n⟩
  choose A hA using fun m n => round_book (ne m n) (neg_neg_of_pos (slack_pos m))

  refine can_close fun b hb => ?_
  obtain ⟨m,hm⟩ := witness_limit hg g0 w point (A := A) (by
      intro q hq m n k
      have e := (hA m n).below (to_level (vt hq m) n) k
      simp only [test,flat,bump_profile] at e
      cash)
    (fun f hf => by
      obtain ⟨x,a,ha⟩ := steep f hf
      refine ⟨x,a,fun m n k => ?_⟩
      rw [sub_eq_add_neg]
      exact (hA m n).below (to_level (Finset.mem_union_left _ ha) n) k)
    ⟨o,ho,eq⟩ hb
  refine (tapped m).buy (A m) _ ?_ (fun _ he => hm.mono fun _ hn =>
    hn.2.trans (le_add_of_nonneg_right he.le))
  filter_upwards [hm] with n hn
  refine ⟨⟨?_,hn.1⟩,fun _ => (hA m n).under⟩
  rw [(hA m n).sites]
  exact ⟨_,to_level (vt ho m) n,eq⟩

variable {x : ℝ}

/-- **DCT improvement rule.** Cost for tapping a destination,
using fences and two weak fixed taps. -/
lemma Guard.improve (h : W.Guard z s) (hx : W.Eval x z)
    {u v' : F.M} {a b : ℝ} (hu : W.Weak z (F.site u) a) (hv : W.Weak z (F.site v') b)
    (d : ℝ) (low : Away s ∨ d < a)
    (g : F.M → ℝ) (hg : Integrable g (Λ F.M)) (g0 : ∀ k, 0 ≤ g k)
    (ex : ∀ k ∈ region s, d+x*k.fst ≤ g k + max (a+⟪u,k⟫) (b+⟪v',k⟫)) :
    W.Can (∫ k, g k ∂Λ F.M) (Lit z (rod (S.core x) d)) := by
  obtain ⟨c,hc⟩ := hx
  rw [← site_core F x] at hc ⊢
  refine h.buy (p := ⟨_,d⟩)
    (t := {⟨u,a⟩,⟨v',b⟩,⟨x • F.H,c⟩}) ?_ ⟨⟨x • F.H,c⟩,by simp,rfl⟩ hg g0 ?_ ?_
  · simpa [hu,hv] using hc.weak
  · rcases low with ⟨f,hf,hb⟩|hb
    · exact .inr ⟨f,hf,by simpa using hb⟩
    · exact .inl ⟨⟨u,a⟩,by simp,by simpa only [Pair.profile,inner_zero_right,add_zero,sub_zero]⟩

  · filter_upwards [clean s] with k clean r hr
    by_cases hk : k ∈ region s
    · have := ex k hk
      left
      rcases le_total (a+⟪u,k⟫) (b+⟪v',k⟫) with g|g
      · exact ⟨⟨v',b⟩,by simp, by
          simp only [Pair.profile,real_inner_smul_left,Frame.inner_H]
          cash⟩
      · exact ⟨⟨u,a⟩,by simp, by
          simp only [Pair.profile,real_inner_smul_left,Frame.inner_H]
          cash⟩
    · simp only [region,mem_ofPred_eq,Fence.side,mem_half,not_forall,not_lt] at hk
      obtain ⟨f,hf,hb⟩ := hk
      exact .inr ⟨f,hf,hb.lt_of_ne (clean f hf).symm⟩

/-- Transport a fixed weak tap to a lower bound on valuation. -/
lemma Guard.transport (h : W.Guard z s) (hx : W.Eval x z)
    (ok : 0 ∈ region s ∨ Away s) {u : F.M} {a : ℝ} (hu : W.Weak z (F.site u) a)
    (d : ℝ) (hd : ∀ k ∈ region s, d+x*k.fst ≤ a+⟪u,k⟫) :
    ‖W.val x z‖ ≤ exp (-d) := by
  refine exp_test (Real.exp_pos _).le ?_
  intro b hb
  rw [Real.exp_lt_exp,neg_lt_neg_iff] at hb
  suffices tap : W.Tap z (rod (S.core x) b) from tap.norm_le

  have low : Away s ∨ b < a := ok.symm.imp_right fun hz =>
    hb.trans_le (by simpa using hd 0 hz)
  simpa only [Tap,integral_zero] using
    h.improve hx hu hu b low (fun _ => 0) (integrable_zero ..) (fun _ => le_rfl)
      (fun k hk => by cash [hd k hk])

lemma Guard.zero (h : W.Guard z s) (hx : W.Eval x z) (ok : Away s)
    (empty : region s = ∅) : W.val x z = 0 := by
  refine norm_le_zero_iff.mp (exp_test le_rfl fun a _ => ?_)
  have g := hx
  obtain ⟨b,hb⟩ := g
  rw [← site_core F x] at hb
  exact h.transport hx (.inr ok) hb.weak a (by simp [empty])

end World
end OAI.NumberTheory.RankCircuits.Virtual
