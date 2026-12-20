module

public import OAI.NumberTheory.RankCircuits.Virtual.Round
public import OAI.NumberTheory.RankCircuits.Momentum.Tails

/-!
# Building blocks for steep split recipes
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

def gapMass (c m : Pair F.M) : ℝ := ‖m.site-c.site‖/(c.score-1-m.score)

/-- Data for crafting one level of a split. Effective increment
bound is lift d times gapMass, with arbitrarily small loss. -/
structure Craft (F : Frame S) (c m : Pair F.M) (t v : Finset (Pair F.M)) : Prop where
  low : m.score < c.score - 1
  center : c ∈ t
  subset : t ⊆ v
  new {p} (hp : p ∈ v) (hn : p ∉ t) (k) :
    min (p.profile k) (m.profile k) ≤ c.profile k
  sites (A : Book F.M) (s : Split F.M)
    (h : A.sites = spots t) (g : s.B.sites = spots v) (l : s.lo = m) :
    SplitSites F A s

namespace Craft

variable {c m : Pair F.M} {t v : Finset (Pair F.M)}
  (C : Craft F c m t v)
  {d ε : ℝ} {A B : Book F.M}

include C

lemma gapMass_nonneg : 0 ≤ gapMass c m := by
  unfold gapMass; exact div_nonneg (norm_nonneg _) (sub_nonneg.mpr C.low.le)

lemma diff_bound (hd : 0 ≤ d) (he : 0 < ε)
    (hA : Round t (-ε) 0 A) (hB : Round v d (d+ε) B) (k) :
    min (B.profile k) (m.profile k) - A.profile k ≤ d+2*ε := by
  obtain ⟨p,hp,E⟩ := hB.above k
  by_cases hn : p ∈ t
  · cash [hA.below hn k]
  · cash [hA.below C.center k, C.new hp hn k]

lemma price_bound (hd : 0 ≤ d) (he : 0 < ε) (he1 : ε ≤ 1)
    (hA : Round t (-ε) 0 A) (hB : Round v d (d+ε) B) :
    ∫ k, max 0 (min (B.profile k) (m.profile k) - A.profile k) ∂Λ F.M ≤
      (d+2*ε)*gapMass c m := by
  let U := {k | c.score-1-m.score < ⟪m.site-c.site,k⟫}
  have meas : MeasurableSet U := measurableSet_halfspace _ _
  have mass : Λ F.M U = ENNReal.ofReal (gapMass c m) :=
    Λ_halfspace _ (sub_pos.mpr C.low)
  have real : (Λ F.M).real U = gapMass c m := by
    rw [Measure.real,mass,ENNReal.toReal_ofReal C.gapMass_nonneg]
  calc
    _ ≤ ∫ k, U.indicator (fun _ => d+2*ε) k ∂Λ F.M := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => le_max_left ..)
        ((integrable_indicator_iff meas).mpr (integrableOn_const (by simp [mass])))
        (Eventually.of_forall fun k => ?_)
      by_cases hk : k ∈ U
      · rw [indicator_of_mem hk]
        exact max_le (by positivity) (C.diff_bound hd he hA hB k)
      · rw [indicator_of_notMem hk]
        have g := hA.below C.center k
        simp only [Pair.profile] at g ⊢
        simp only [U, mem_ofPred_eq, inner_sub_left, not_lt] at hk
        cash
    _ = _ := by rw [integral_indicator meas,setIntegral_const,real,smul_eq_mul,mul_comm]

lemma make (hd : 0 ≤ d) {b} (hb : d*gapMass c m < b) :
    ∃ (A : Book F.M) (s : Split F.M),
      (SplitGood F A s ∧ splitBill F A s ≤ b) ∧
      (∀ p ∈ A.pairs, Under p t) ∧
      (∀ p ∈ v, Under (bump d p) s.B.pairs) ∧
      s.lo = m := by
  obtain ⟨ε,he,he1,budget⟩ : ∃ ε > (0 : ℝ), ε ≤ 1 ∧ (d+2*ε)*gapMass c m ≤ b := by
    have f : Continuous fun ε => (d+2*ε)*gapMass c m := by fun_prop
    have : ∀ᶠ ε in 𝓝[>] (0:ℝ), (d+2*ε)*gapMass c m < b :=
      (f.continuousWithinAt).eventually (gt_mem_nhds (by simpa using hb))

    obtain ⟨ε,hε,h⟩ := ((eventually_mem_set.mpr
      (Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).and this).exists
    exact ⟨ε,hε.1,hε.2,h.le⟩
  obtain ⟨A,hA⟩ := round_book ⟨_,C.center⟩ (neg_neg_of_pos he)
  obtain ⟨B,hB⟩ := round_book ⟨_,C.subset C.center⟩ (lt_add_of_pos_right d he)
  have low : m.score < A.row.score := C.low.trans_le
    ((show c.score - 1 ≤ c.score + -ε by cash).trans (hA.low C.center).score_le)
  let s : Split F.M := ⟨B,m,C.low.trans_le
    ((show c.score-1 ≤ c.score by cash).trans (hB.over hd (C.subset C.center)).score_le)⟩
  refine ⟨A,s,⟨?_,(C.price_bound hd he he1 hA hB).trans budget⟩,
    fun _ => hA.under,fun _ => hB.low,rfl⟩
  refine ⟨?_,low,C.sites A s hA.sites hB.sites rfl,_, C.diff_bound hd he hA hB⟩
  intro p hp
  obtain ⟨q,hq,f⟩ := hA.under hp
  exact (hB.over hd (C.subset hq)).weaken f

end Craft

def slack (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

lemma slack_pos (n) : 0 < slack n := by unfold slack; positivity

lemma slack_small {ε} (h : 0 < ε) : ∀ᶠ n in atTop, slack n ≤ ε :=
  tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds h)

variable {T V : Lines F} {d : ℕ → ℝ} {c m : Line F.M}

/-- Strengthened guarantees of this split. -/
structure Promise (V : Lines F) (d : ℕ → ℝ) (m : Line F.M) (R : Recipe F T) : Prop where
  lo : ∀ᶠ n in atTop, (m n).Fits (R.s n).lo
  row (p) (hp : p ∈ V) : ∀ᶠ n in atTop, Under (bump (d n) (p n)) (R.s n).B.pairs

lemma eventual_choice {X : Type*} {P : ℕ → X → Prop}
    (h : ∀ᶠ n in atTop, ∃ x, P n x) : ∃ a : ℕ → X, ∀ᶠ n in atTop, P n (a n) := by
  obtain ⟨_,x,-⟩ := h.exists
  exact ⟨fun n => if g : ∃ x, P n x then g.choose else x, h.mono fun _ hn => by
    beta_reduce; rw [dite_eq_left hn]; exact hn.choose_spec⟩

lemma promising
    (h : ∀ᶠ n in atTop, Craft F (c n) (m n) (level T n) (level V n) ∧
      0 ≤ d n ∧ d n * gapMass (c n) (m n) < slack n) :
    ∃ R : Recipe F T, Promise V d m R := by
  have ex := h.mono fun _ hn => hn.1.make hn.2.1 hn.2.2
  obtain ⟨A,hA⟩ := eventual_choice ex
  obtain ⟨s,hs⟩ := eventual_choice hA
  let R : Recipe F T := {
    A := A
    s := s
    good := hs.mono fun _ hn => ⟨hn.1.1,hn.2.1⟩
    bill := fun _ he => (hs.and (slack_small he)).mono fun _ hn =>
      hn.1.1.2.trans (by simpa using hn.2)
  }
  exact ⟨R, hs.mono (fun n hn => by
    change (m n).Fits (s n).lo
    rw [hn.2.2.2]; exact fits_refl _),
    fun _ hp => hs.mono fun _ hn => hn.2.2.1 _ (to_level hp _)⟩


/-- Choosing lo sufficiently low. -/
lemma gap_small (p : Pair F.M) (x : F.M) (d ε : ℝ) (he : 0 < ε) :
    ∃ a < p.score-1, d * gapMass p ⟨x,a⟩ < ε := by
  obtain ⟨b,hb⟩ := exists_gt (max 0 (d * ‖x-p.site‖/ε))
  refine ⟨p.score - 1 - b, by cash,?_⟩
  change d * (‖x-p.site‖/(p.score-1-(p.score-1-b))) < ε
  rw [sub_sub_cancel,← mul_div_assoc]
  cash

/-- Error preparation at arbitrary extra sites. -/
lemma promise_error (hc : c ∈ T) (u : ℕ → F.M) :
    ∃ (a : ℕ → ℝ) (R : Recipe F T),
      Promise T (fun n => n) (fun n => ⟨u n,a n⟩) R := by
  choose a ha hb using fun n => gap_small (c n) (u n) n _ (slack_pos n)
  refine ⟨a,promising (c := c) (Eventually.of_forall fun n => ?_)⟩
  refine ⟨⟨ha n,to_level hc _,le_rfl,fun h g => (g h).elim,?_⟩,Nat.cast_nonneg _,hb n⟩
  exact fun _ _ h g _ => .inr (.inl (g.trans h.symm))

variable {x h : ℝ} {f : Fence F}

/-- Width-cancellation alternatives available here. -/
def Allowed (T : Lines F) (x h : ℝ) (f : Fence F) :=
  (∃ a : ℕ → ℝ, (fun n => (⟨f.loc x n, a n⟩ : Pair F.M)) ∈ T) ∨
    (T = {axis F x h} ∧ ∃ r, f = east F r)

lemma spots_level_insert (T : Lines F) (p : Line F.M) (n) :
    spots (level (insert p T) n) = insert (p n).site (spots (level T n)) := by
  simp [level,spots,Set.image_insert_eq]

lemma exact_craft (hc : axis F x h ∈ T) (hf : 0 ≤ f.b) (ok : Allowed T x h f)
    (n) (hn : 0 < n) :
    Craft F (axis F x h n) (f.line x (h-2) n) (level T n)
      (level (insert (f.flip.line x (h-2)) T) n) := by
  refine ⟨?_,to_level hc _,?_,?_,?_⟩
  · change h - 2 - n*f.b < h-1
    cash
  · simp [level]
  · intro p hp hnot k
    rw [level,Finset.image_insert] at hp
    rcases Finset.mem_insert.mp hp with rfl|h'
    · rw [Fence.line_profile,Fence.line_profile,axis_profile]
      simp only [Fence.flip,inner_neg_left]
      cash
    · exact (hnot h').elim

  · intro A s hA hB hm
    rcases ok with ⟨a,ha⟩ | ⟨rfl,r,rfl⟩
    · left
      rw [hA,hm]
      exact ⟨_,to_level ha n,rfl⟩
    · rw [spots_level_insert,← hA] at hB
      have spotsA : A.sites = {Scene.xy x 0} := by
        simp [hA,spots,level,axis,rod]
      right; right
      refine ⟨-(n:ℝ)+x,x,n+x,by cash,by cash,spotsA,?_,?_⟩
      · change s.B.sites = insert ((west F r).loc x n) A.sites at hB
        rw [hB,west_loc,core_xy,spotsA,Set.pair_comm]
      · rw [hm]; exact (east_loc ..).trans (core_xy ..)

lemma promise_exact (hc : axis F x h ∈ T) (hf : 0 ≤ f.b) (ok : Allowed T x h f) :
    ∃ R : Recipe F T, Promise (insert (f.flip.line x (h-2)) T) (fun _ => 0) (f.line x (h-2)) R :=
  promising ((eventually_gt_atTop 0).mono fun n hn =>
    ⟨exact_craft hc hf ok n hn,le_rfl,by rw [zero_mul]; exact slack_pos n⟩)

end OAI.NumberTheory.RankCircuits.Virtual
