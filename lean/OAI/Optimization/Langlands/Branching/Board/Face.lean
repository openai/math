module
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Order.Zorn

/-!
An abstract face argument to pick a **single** global price from an envelope,
without losing the pointwise adelic product bound. No convexity is required.
-/

@[expose] public section

namespace OAI.Optimization.Langlands.Branching

open Set Filter
open scoped Topology

universe u v w

/-- Global score data on tests `T` and states `G`. Tests can be combined (add scores)
and dilated (multiply *global* scores). -/
structure Board (T : Type u) (G : Type v) [TopologicalSpace G] where
  score : T → G → ℝ
  cont : ∀ X, Continuous (score X)
  plus : T → T → T
  score_plus : ∀ X Y g, score (plus X Y) g = score X g + score Y g
  dil : T → ℕ → T
  score_dil : ∀ X n g, score (dil X n) g = (n+1 : ℝ) * score X g

variable {T : Type u} {G : Type v} [TopologicalSpace G]

namespace Board

/-- Local scores (already net of charges), indexed by `I`. -/
structure Session (b : Board T G) (I : Type) (W : Type w) [TopologicalSpace W] where
  loc : T → I → W → ℝ
  cont : ∀ X i, Continuous (loc X i)
  weight : I → ℝ
  pos : ∀ i, 0 < weight i
  cost : T → ℝ
  loc_plus : ∀ X Y i w, loc (b.plus X Y) i w = loc X i w + loc Y i w
  cost_plus : ∀ X Y, cost (b.plus X Y) ≤ cost X + cost Y
  cost_dil : ∀ X n, cost (b.dil X n) ≤ cost X

variable (b : Board T G)

def face (s : Set G) (X : T) : Set G :=
  {g ∈ s | ∀ h ∈ s, b.score X h ≤ b.score X g}

lemma face_closed {s : Set G} (hs : IsClosed s) (X : T) : IsClosed (b.face s X) := by
  simp only [face, ofPred_and, ofPred_forall]
  exact hs.inter (isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_le continuous_const (b.cont X))

lemma face_nonempty {s : Set G} (hs : IsCompact s) (hne : s.Nonempty) (X : T) :
    (b.face s X).Nonempty :=
  hs.exists_isMaxOn hne (b.cont X).continuousOn |>.imp fun _ h => ⟨h.1, fun _ hx => h.2 hx⟩

def rep (X : T) : ℕ → T
  | 0 => X
  | n+1 => b.plus (rep X n) X

lemma score_rep (X : T) (n : ℕ) (g : G) :
    b.score (b.rep X n) g = (n+1 : ℝ) * b.score X g := by
  induction n with
  | zero => simp [rep]
  | succ n ih => rw [rep,score_plus,ih]; push_cast; ring

-- Any bounded linear perturbation cannot asymptotically improve off a maximizing face.
private lemma perturb {s : Set G} (hs : IsCompact s)
    (X : T) {g : G} (hg : g ∈ b.face s X) {f : G → ℝ} (hf : Continuous f)
    {M : ℝ} (h : ∀ x ∈ b.face s X, f x < M) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ s,
      (n+1 : ℝ) * (b.score X x - b.score X g) + f x ≤ M := by
  let K := s ∩ {x | M ≤ f x}
  have hk : IsCompact K := hs.inter_right (isClosed_le continuous_const hf)
  by_cases he : K.Nonempty
  · obtain ⟨a,ha,hmax⟩ := hk.exists_isMaxOn he (b.cont X).continuousOn
    obtain ⟨y,-,hy⟩ := hk.exists_isMaxOn he hf.continuousOn
    have hp : 0 < b.score X g - b.score X a := by
      rw [sub_pos]
      by_contra! ge
      exact (h a ⟨ha.1,fun x hx => (hg.2 x hx).trans ge⟩).not_ge ha.2
    obtain ⟨m,hm⟩ := exists_nat_gt ((f y - M) / (b.score X g - b.score X a))
    filter_upwards [eventually_ge_atTop m] with n hn x hx
    rcases le_total M (f x) with h'|h'
    · have hx' : x ∈ K := ⟨hx,h'⟩
      have h₁ := mul_le_mul_of_nonneg_left (hmax hx') (show 0 ≤ (n+1:ℝ) by positivity)
      have h₂ := (div_le_iff₀ hp).mp (hm.le.trans (show (m:ℝ) ≤ n+1 by
        exact (Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one)))
      have h₃ : f x ≤ f y := hy hx'
      linarith only [h₁,h₂,h₃]
    · exact (add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.mpr (hg.2 x hx)))).trans h'
  · exact Eventually.of_forall (fun n x hx =>
      (add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.mpr (hg.2 x hx)))).trans
        (le_of_not_gt (fun ht => he ⟨x,hx,ht.le⟩)))

namespace Session

variable {I : Type} {W : Type w} [TopologicalSpace W] {b : Board T G}
variable (p : Session b I W)

/-- A witness is dominated test-by-test by global maxima. -/
def Good (s : Set G) (w : W) : Prop :=
  ∀ X i, ∃ g ∈ s, p.loc X i w ≤ b.score X g

lemma loc_rep (X : T) (n : ℕ) (i : I) (w : W) :
    p.loc (b.rep X n) i w = (n+1 : ℝ) * p.loc X i w := by
  induction n with
  | zero => simp [rep]
  | succ n ih => rw [rep,p.loc_plus,ih]; push_cast; ring

lemma cost_rep (X : T) (n : ℕ) :
    p.cost (b.rep X n) ≤ (n+1 : ℝ) * p.cost X := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    rw [rep]
    refine (p.cost_plus ..).trans ?_
    push_cast
    linarith

variable [Fintype I]

def deficit (X : T) (g : G) (w : W) : ℝ :=
  ∑ i, p.weight i * (b.score X g - p.loc X i w)

def Passes (s : Set G) : Prop :=
  ∀ X, ∃ w, p.Good s w ∧ ∀ g ∈ s, p.deficit X g w ≤ p.cost X

lemma cont_deficit (X : T) (g : G) : Continuous (p.deficit X g) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul
    (continuous_const.sub (p.cont X i))

lemma deficit_plus (X Y : T) (g : G) (w : W) :
    p.deficit (b.plus X Y) g w = p.deficit X g w + p.deficit Y g w := by
  simp only [deficit, score_plus, p.loc_plus, ← Finset.sum_add_distrib]
  congr 1
  ext
  ring

lemma deficit_rep (X : T) (n : ℕ) (g : G) (w : W) :
    p.deficit (b.rep X n) g w = (n+1 : ℝ) * p.deficit X g w := by
  induction n with
  | zero => simp [rep]
  | succ n ih => rw [rep,deficit_plus,ih]; push_cast; ring

private lemma limit {A : Type*} {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (l : Ultrafilter A) (f : A → K) : ∃ x, Tendsto f l (𝓝 x) := by
  obtain ⟨x,-,h⟩ := isCompact_iff_ultrafilter_le_nhds.mp isCompact_univ (l.map f) (by simp)
  exact ⟨x,h⟩

private lemma of_bounded {x C : ℝ} (h : ∀ n : ℕ, (n+1 : ℝ) * x ≤ C) : x ≤ 0 := by
  by_contra! h'
  obtain ⟨n,hn⟩ := exists_nat_gt (C / x)
  linarith [(div_lt_iff₀ h').mp hn,h n]

variable [CompactSpace G]

omit [Fintype I] in
private lemma good_face_limit {s : Set G} (hs : IsClosed s) (X : T)
    {g : G} (hg : g ∈ b.face s X)
    {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    (w : ℕ → W) (hw : ∀ n, p.Good s (w n))
    (hgap : ∀ i, ∃ C, ∀ n, b.score (b.dil X n) g - p.loc (b.dil X n) i (w n) ≤ C)
    {z : W} (hz : Tendsto w l (𝓝 z)) :
    p.Good (b.face s X) z := by
  intro Y i
  obtain ⟨C,hC⟩ := hgap i
  obtain ⟨a,ha⟩ := b.face_nonempty (b.face_closed hs X).isCompact ⟨g,hg⟩ Y
  refine ⟨a,ha.1,sub_nonpos.mp (of_bounded (C := 1+C) ?_)⟩
  intro m
  suffices h : p.loc (b.rep Y m) i z ≤ b.score (b.rep Y m) a + 1 + C by
    rw [p.loc_rep,b.score_rep] at h
    linarith only [h]
  refine le_of_tendsto (((p.cont _ _).tendsto _).comp hz) ?_
  have h := b.perturb hs.isCompact X hg (b.cont (b.rep Y m))
    (M := b.score (b.rep Y m) a + 1) (fun x hx => by
      apply lt_add_of_le_of_pos _ one_pos
      rw [score_rep,score_rep]
      exact mul_le_mul_of_nonneg_left (ha.2 x hx) (by positivity))
  filter_upwards [h.filter_mono hl] with n hn
  obtain ⟨x,hx,h⟩ := hw n (b.plus (b.dil X n) (b.rep Y m)) i
  rw [p.loc_plus,b.score_plus,b.score_dil] at h
  specialize hC n
  rw [b.score_dil] at hC
  simp only [Function.comp_apply]
  linarith only [h,hC,hn x hx]

variable [CompactSpace W]

private lemma face_with_overhead {s : Set G} (hs : IsClosed s) (hne : s.Nonempty)
    (h : p.Passes s) (X Y : T) :
    ∃ z, p.Good (b.face s X) z ∧
      ∀ g ∈ b.face s X, p.deficit Y g z ≤ p.cost X + p.cost Y := by
  choose w hw hgood using fun n => h (b.plus (b.dil X n) Y)
  obtain ⟨z,hz⟩ := limit (Ultrafilter.of atTop) w
  have hn (n : ℕ) (g) (hg : g ∈ b.face s X) (i : I) :
      0 ≤ p.weight i * (b.score (b.dil X n) g - p.loc (b.dil X n) i (w n)) := by
    obtain ⟨a,ha,hi⟩ := hw n (b.dil X n) i
    refine mul_nonneg (p.pos i).le (sub_nonneg.mpr (hi.trans ?_))
    rw [score_dil,score_dil]
    gcongr
    exact hg.2 a ha
  have hd (n : ℕ) (g) (hg : g ∈ b.face s X) :
      p.deficit (b.dil X n) g (w n) + p.deficit Y g (w n) ≤ p.cost X + p.cost Y := by
    rw [← p.deficit_plus]
    exact (hgood n g hg.1).trans ((p.cost_plus ..).trans (by gcongr; exact p.cost_dil ..))
  refine ⟨z,?_,fun g hg => ?_⟩
  · obtain ⟨g,hg⟩ := b.face_nonempty hs.isCompact hne X
    obtain ⟨a,ha⟩ := (isCompact_univ.image (p.cont_deficit Y g)).bddBelow
    refine p.good_face_limit hs X hg (Ultrafilter.of_le atTop) w hw ?_ hz
    intro i
    refine ⟨(p.cost X + p.cost Y - a) / p.weight i, fun n => ?_⟩
    rw [le_div_iff₀ (p.pos i),mul_comm]
    refine le_trans (Finset.single_le_sum (fun j _ => hn n g hg j) (Finset.mem_univ i)) ?_
    change p.deficit (b.dil X n) g (w n) ≤ _
    have hy : a ≤ p.deficit Y g (w n) := ha ⟨_,mem_univ _,rfl⟩
    linarith only [hy,hd n g hg]
  · refine le_of_tendsto (((p.cont_deficit Y g).tendsto _).comp hz)
      (Eventually.of_forall fun n => ?_)
    exact le_trans (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => hn n g hg i)) (hd n g hg)

omit [Fintype I] [CompactSpace W] in
private lemma good_limit {A : Type*} (l : Ultrafilter A) (s : A → Set G) (S : Set G)
    (hs : ∀ f : A → G, (∀ a, f a ∈ s a) → ∀ g, Tendsto f l (𝓝 g) → g ∈ S)
    {w : A → W} {z : W} (hz : Tendsto w l (𝓝 z)) (h : ∀ a, p.Good (s a) (w a)) :
    p.Good S z := by
  intro X i
  choose f hf he using fun a => h a X i
  obtain ⟨g,hg⟩ := limit l f
  exact ⟨g,hs f hf g hg,
    le_of_tendsto_of_tendsto' (((p.cont _ _).tendsto _).comp hz)
      (((b.cont _).tendsto _).comp hg) he⟩

lemma passes_face {s : Set G} (hs : IsClosed s) (hne : s.Nonempty)
    (h : p.Passes s) (X : T) : p.Passes (b.face s X) := by
  intro Y
  choose w hw hd using fun n => p.face_with_overhead hs hne h X (b.rep Y n)
  obtain ⟨z,hz⟩ := limit (Ultrafilter.of atTop) w
  refine ⟨z,p.good_limit _ _ _ (fun f hf _ ht =>
    (b.face_closed hs X).mem_of_tendsto ht (Eventually.of_forall hf)) hz hw,fun g hg => ?_⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨m,hm⟩ := exists_nat_gt (p.cost X / ε)
  refine le_of_tendsto (((p.cont_deficit Y g).tendsto _).comp hz) ?_
  filter_upwards [(eventually_ge_atTop m).filter_mono (Ultrafilter.of_le _)] with n hn
  have hc : p.cost X ≤ (n+1 : ℝ) * ε :=
    (div_le_iff₀ hε).mp (hm.le.trans ((Nat.cast_le.mpr hn).trans (by linarith)))
  apply le_of_mul_le_mul_left _ (show 0 < (n+1 : ℝ) by positivity)
  rw [Function.comp_apply, ← deficit_rep, mul_add, add_comm]
  exact (hd n g hg).trans (add_le_add hc (p.cost_rep ..))

lemma passes_iInter {A : Type*} [Preorder A] [Nonempty A] [IsDirectedOrder A]
    {s : A → Set G} (hs : ∀ a, IsClosed (s a)) (hm : Antitone s)
    (h : ∀ a, p.Passes (s a)) : p.Passes (⋂ a, s a) := by
  intro X
  choose w hw hd using fun a => h a X
  obtain ⟨z,hz⟩ := limit (Ultrafilter.of atTop) w
  refine ⟨z,p.good_limit _ s _ ?_ hz hw,fun g hg => ?_⟩
  · intro f hf g ht
    refine mem_iInter.mpr fun a => (hs a).mem_of_tendsto ht ?_
    filter_upwards [(eventually_ge_atTop a).filter_mono (Ultrafilter.of_le _)] with c hc
    exact hm hc (hf c)
  · exact le_of_tendsto (((p.cont_deficit X g).tendsto _).comp hz)
      (Eventually.of_forall fun a => hd a g (mem_iInter.mp hg a))

end Session

variable [CompactSpace G]

/-- Select one state maximizing a prescribed score. Simultaneously for **all**
sessions, the product bound (passing) at the envelope is inherited by this state. -/
theorem select [Nonempty G] (X : T) :
    ∃ g, (∀ a, b.score X a ≤ b.score X g) ∧
      ∀ {I : Type} {W : Type w} [TopologicalSpace W] [CompactSpace W] [Fintype I]
        (p : Session b I W), p.Passes univ → p.Passes {g} := by
  let S : Set (Set G) := {s | IsClosed s ∧ s.Nonempty ∧
    ∀ {I : Type} {W : Type w} [TopologicalSpace W] [CompactSpace W] [Fintype I]
      (p : Session b I W), p.Passes univ → p.Passes s}
  have h0 : univ ∈ S :=
    ⟨isClosed_univ, univ_nonempty, by intros; assumption⟩
  have hf {s} (hs : s ∈ S) (Y : T) : b.face s Y ∈ S := by
    refine ⟨b.face_closed hs.1 _, b.face_nonempty hs.1.isCompact hs.2.1 _, ?_⟩
    intro I W _ _ _ p h
    exact p.passes_face hs.1 hs.2.1 (hs.2.2 p h) _
  suffices H : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ s ∈ S, ∀ t ∈ c, s ⊆ t by
    obtain ⟨s,hsub,hs,hmin⟩ := zorn_superset_nonempty S H _ (hf h0 X)
    obtain ⟨g,hg⟩ := hs.2.1
    refine ⟨g,fun a => (hsub hg).2 a (mem_univ _),?_⟩
    intro I W _ _ _ p h Y
    obtain ⟨w,hw,hd⟩ := hs.2.2 p h Y
    refine ⟨w,?_, by rintro _ rfl; exact hd _ hg⟩
    intro Z i
    obtain ⟨a,ha,hi⟩ := hw Z i
    have hZ : s ⊆ b.face s Z := hmin (hf hs Z) (fun _ hz => hz.1)
    exact ⟨g,rfl,hi.trans ((hZ hg).2 a ha)⟩
  · intro c h hc hn
    let s (a : OrderDual c) := a.1
    have : Nonempty (OrderDual c) := hn.to_subtype
    have : IsDirectedOrder (OrderDual c) := by
      constructor
      intro a d
      rcases hc.total a.2 d.2 with hd|hd
      · exact ⟨a,le_rfl,hd⟩
      · exact ⟨d,hd,le_rfl⟩
    have hm : Antitone s := fun _ _ ha => ha
    have hs a : IsClosed (s a) := (h a.2).1
    refine ⟨⋂ a, s a, ⟨isClosed_iInter hs, ?_, ?_⟩,
      fun t ht => iInter_subset s ⟨t,ht⟩⟩
    · exact IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed s
        hm.directed_ge (fun a => (h a.2).2.1) (fun a => (hs a).isCompact) hs
    · intro I W _ _ _ p hp
      exact p.passes_iInter hs hm (fun a => (h a.2).2.2 p hp)

end Board

end OAI.Optimization.Langlands.Branching
