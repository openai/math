module

public import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.CAT0Sector

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Pixel.PixelOps
public import OAI.NumberTheory.Langlands.Score2.ScoreBT
import OAI.NumberTheory.Langlands.FlagOps
public import OAI.Probability.Langlands.ProbabilityDefs
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.ScoreComplete
import OAI.NumberTheory.Langlands.BTMetric
import OAI.NumberTheory.Langlands.Majorant

/-!
# Contraction calculus for extending the depth activation

A monotone, mean-preserving operation commuting with constant shifts
contracts, in a form suited to the Pad theorem.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.BrakeFluid

open Probability.Langlands

open Tiles _root_.MeasureTheory

section
variable {T : Type} [CompleteLattice T] [Ranked T] [CutOK T]

lemma d1 (x y : Score2 T) : x.d1 y = gap x y + gap y x := by
  have rf := x.realizes_fst y.toScore
  have rg := x.realizes_snd y.toScore
  rw [rf.d1 rg, gap, gap, inf_comm y x]
  simp only [Score2.rk_eq,Score2.toScore_inf, rf.mean,rg.mean,(rf.inf rg).mean]
  have i := rf.integrable x.l2.l1
  have j := rg.integrable y.l2.l1
  erw [← integral_sub i (i.inf j), ← integral_sub j (i.inf j),
    ← integral_add (i.sub (i.inf j)) (j.sub (i.inf j))]
  refine integral_congr_ae (.of_forall (fun z => ?_))
  change |z.1 - z.2| = (z.1 - (_ ⊓ _)) + (z.2 - (_ ⊓ _))
  cases le_total z.1 z.2 with
  | inl h => rw [abs_of_nonpos (sub_nonpos.mpr h), inf_eq_left.mpr h]; ring
  | inr h => rw [abs_of_nonneg (sub_nonneg.mpr h), inf_eq_right.mpr h]; ring

lemma call (x : Score2 T) (t : ℝ) :
    callPayoff x.law t = gap x (.constant t) := by
  simp [gap, Score2.rk_eq,Score.mean_inf_eq x.l2.l1]

lemma translate (x : Score2 T) (t : ℝ) : x.addConst t = x + .constant t :=
  Score2.toScore_injective (x.toScore.addConst_eq_add t)
end

variable {K : Sky} {S : Static} {F : Surface K S}
variable {L : Shape K} {p : Pixel L} {A : Alphabet}

lemma paint_c (h : F.SlotLaw) (t : ℝ) :
    p.paint F (fun _ => (.constant t : S.Flag A)) = .constant t := by
  rw [p.paint_const h, Screen.play_constant]

lemma paint_meet (h : F.SlotLaw) (x y : p.pane → S.Flag A) :
    p.paint F (x ⊓ y) = p.paint F x ⊓ p.paint F y := by
  refine p.flag_ext h fun i => ?_
  rw [((p.split h).exact i).flag_inf,p.proj_paint h,p.proj_paint h,p.proj_paint h]
  exact Screen.play_inf ..

lemma paint_shift (h : F.SlotLaw) (x : p.pane → S.Flag A) (t : ℝ) :
    p.paint F (fun i => (x i).addConst t) = (p.paint F x).addConst t := by
  simp_rw [translate]
  rw [p.paint_add h,paint_c h]

structure Normal (F : Surface K S) (G : Set (p.pane → S.Flag A))
    (u : (p.pane → S.Flag A) → F.board.Flag A) : Prop where
  shift {x} : x ∈ G → ∀ t, (fun i => (x i).addConst t) ∈ G ∧
    u (fun i => (x i).addConst t) = (u x).addConst t
  meet {x y} : x ∈ G → y ∈ G → x ⊓ y ∈ G
  mono : MonotoneOn u G
  mean {x} : x ∈ G → (u x).mean = (p.paint F x).mean

namespace Normal
variable {G : Set (p.pane → S.Flag A)} {u : (p.pane → S.Flag A) → F.board.Flag A}
variable (e : Normal F G u) (h : F.SlotLaw)
variable {x y : p.pane → S.Flag A}
include e h

lemma test (hx : x ∈ G) (hy : y ∈ G) :
    gap (u x) (u y) ≤ gap (p.paint F x) (p.paint F y) := by
  have hm := e.meet hx hy
  have hle : u (x ⊓ y) ≤ u x ⊓ u y :=
    le_inf (e.mono hm hx inf_le_left) (e.mono hm hy inf_le_right)
  unfold gap
  simp only [Score2.rk_eq, e.mean hx, ← paint_meet h, ← e.mean hm]
  exact sub_le_sub_left (rk_mono hle) _

lemma d1_le (hx : x ∈ G) (hy : y ∈ G) :
    (u x).d1 (u y) ≤ (p.paint F x).d1 (p.paint F y) := by
  rw [d1,d1]
  exact add_le_add (e.test h hx hy) (e.test h hy hx)

lemma call_le (hx : x ∈ G) (t : ℝ) (hc : (fun _ => .constant t) ∈ G)
    (hu : u (fun _ => .constant t) = .constant t) :
    callPayoff (u x).law t ≤ callPayoff (p.paint F x).law t := by
  rw [call,call, ←hu, ← paint_c h]
  exact e.test h hx hc

lemma pressure (hx : x ∈ G) (hy : y ∈ G) :
    (∫ t in Set.Ici 0, gap (u y) ((u x).addConst t)) ≤
      ∫ t in Set.Ici 0, gap (p.paint F y) ((p.paint F x).addConst t) := by
  refine integral_mono (Score2.integrable_gap_shift ..) (Score2.integrable_gap_shift ..) ?_
  intro t
  dsimp only
  rw [← (e.shift hx t).2, ← paint_shift h]
  exact e.test h hy (e.shift hx t).1

lemma dist_le (hx : x ∈ G) (hy : y ∈ G) :
    dist (u x) (u y) ≤ dist (p.paint F x) (p.paint F y) := by
  rw [dist_eq_d₂, dist_eq_d₂, d₂, d₂]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (add_le_add (e.pressure h hx hy) (e.pressure h hy hx)) (by norm_num))

lemma lip : LipschitzOnWith 1 u G := by
  refine LipschitzOnWith.of_dist_le_mul (fun x hx y hy => (e.dist_le h hx hy).trans ?_)
  rw [NNReal.coe_one, one_mul]
  exact p.dist_paint_le h (fun i => dist_le_pi_dist x y i)

end Normal

lemma cont_paint (h : F.SlotLaw) : Continuous (fun x : p.pane → S.Flag A => p.paint F x) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun x y => ?_)
  rw [NNReal.coe_one,one_mul]
  exact p.dist_paint_le h (fun i => dist_le_pi_dist x y i)

private lemma limits₂ {α β : Type} [TopologicalSpace α] [TopologicalSpace β]
    [Preorder β] [OrderClosedTopology β]
    {G : Set α} (den : Dense G) {f g : α × α → β} (cf : Continuous f) (cg : Continuous g)
    (h : ∀ x ∈ G, ∀ y ∈ G, f (x,y) ≤ g (x,y)) (x y : α) :
    f (x,y) ≤ g (x,y) := by
  refine (isClosed_le cf cg).closure_subset_iff.mpr ?_ (den.prod den (x,y))
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  exact h x hx y hy

lemma Normal.complete {G : Set (p.pane → S.Flag A)} {u : (p.pane → S.Flag A) → F.board.Flag A}
    (e : Normal F G u) (h : F.SlotLaw) (dense : Dense G) :
    ∃ v, Set.EqOn v u G ∧ Continuous v ∧ Normal F Set.univ v := by
  have c := (e.lip h).to_restrict.uniformContinuous
  let v := dense.extend (G.domRestrict u)
  have cv : Continuous v := (dense.uniformContinuous_extend c).continuous

  have agree : Set.EqOn v u G := fun x hx => dense.extend_eq c.continuous ⟨x,hx⟩
  have sh (t : ℝ) : Continuous (fun x : p.pane → S.Flag A =>
      v (fun i => (x i).addConst t)) :=
    by
      refine Continuous.comp cv (f := fun (x : p.pane → S.Flag A) i => (x i).addConst t) ?_
      apply continuous_pi
      intro i
      change Continuous (fun x : p.pane → S.Flag A => (x i).addConst t)
      exact (BTMetric.continuous_shift (X:=S.Flag A)).comp
        (f := fun x : p.pane → S.Flag A => (x i,t)) ((continuous_apply i).prodMk (continuous_const (y:=t)))
  refine ⟨v,agree,cv, ?_,by simp,?_,?_⟩
  · intro x _ t
    refine ⟨trivial, ?_⟩
    refine isClosed_eq (sh t)
      (BTMetric.continuous_shift.comp (cv.prodMk continuous_const)) |>.closure_subset_iff.mpr
      ?_ (dense x)
    intro y hy
    change v (fun i => (y i).addConst t) = (v y).addConst t
    rw [agree (e.shift hy t).1,agree hy,(e.shift hy t).2]

  · intro x _ y _ hxy
    have cm : Continuous (fun z : (p.pane → S.Flag A) × (p.pane → S.Flag A) =>
        v (z.1 ⊓ z.2)) := by
      let T := p.pane → S.Flag A
      refine cv.comp (f := fun z : T × T => z.1 ⊓ z.2) ?_
      apply continuous_pi
      intro i
      have ca : Continuous (fun x : T => x i) := continuous_apply i
      exact (BTMetric.lipschitz_inf (X:=S.Flag A)).continuous.comp
        (f := fun z : T × T => (z.1 i,z.2 i))
          ((ca.comp continuous_fst).prodMk (ca.comp continuous_snd))
    rw [← inf_eq_left.mpr hxy]
    let := BTMetric.orderClosedTopology (F.board.Flag A)
    have cy : Continuous (fun z : (p.pane → S.Flag A) × (p.pane → S.Flag A) => v z.2) :=
      cv.comp continuous_snd
    refine limits₂ dense cm cy ?_ x y
    intro z hz w hw
    change v (z ⊓ w) ≤ v w
    rw [agree (e.meet hz hw), agree hw]
    exact e.mono (e.meet hz hw) hw inf_le_right
  · intro x _
    refine (isClosed_eq (BTMetric.continuous_rk.comp cv)
      (BTMetric.continuous_rk.comp (cont_paint (p:=p) (A:=A) h))).closure_subset_iff.mpr ?_ (dense x)
    intro y hy
    change (v y).mean = _
    rw [agree hy]
    exact e.mean hy

section
open _root_.Filter Topology

def Pool (S : Static) (p : Pixel L) (A : Alphabet) : Set (p.pane → S.Flag A) :=
  {x | ∀ i, (x i).Bounded}

private lemma plus {T : Type} [CompleteLattice T] [Ranked T] [CutOK T]
    {x y : Score2 T} {f g : ℝ → Score2 T}
    (hf : Tendsto f atTop (𝓝 x)) (hg : Tendsto g atTop (𝓝 y)) :
    Tendsto (fun t => f t + g t) atTop (𝓝 (x+y)) := by
  rw [tendsto_iff_dist_tendsto_zero] at *
  have h := hf.add hg
  rw [add_zero] at h
  refine squeeze_zero (fun _ => dist_nonneg) ?_ h
  intro t
  rw [← Score2.coneAdd_eq, ← Score2.coneAdd_eq]
  exact dist_coneAdd_le ..

private def trim (x : p.pane → S.Flag A) (t : ℝ) (i) := (x i).clip (-t) t

private lemma pool_trim (x : p.pane → S.Flag A) (t : ℝ) :
    trim x t ∈ Pool S p A :=
  fun i => Score.bounded_clip (x i).toScore _ _

private lemma limit (x : p.pane → S.Flag A) : Tendsto (trim x) atTop (𝓝 x) :=
  tendsto_pi_nhds.mpr (fun i => (x i).tendsto_clip_symm)

lemma dense_pool : Dense (Pool S p A) :=
  fun x => mem_closure_of_tendsto (limit x) (.of_forall (pool_trim x))

variable {u v : ∀ A, (p.pane → S.Flag A) → F.board.Flag A}

structure Extends (F : Surface K S) (p : Pixel L)
    (u v : ∀ A, (p.pane → S.Flag A) → F.board.Flag A) : Prop where
  agree (A : Alphabet) : Set.EqOn (v A) (u A) (Pool S p A)
  cont (A : Alphabet) : Continuous (v A)

lemma extend (e : ∀ A, Normal F (Pool S p A) (u A)) (h : F.SlotLaw) :
    ∃ v, Extends F p u v ∧ ∀ A, Normal F Set.univ (v A) := by
  choose v hv hc he using fun A => (e A).complete h dense_pool
  exact ⟨v,⟨hv,hc⟩,he⟩

namespace Extends
variable (e : Extends F p u v)
include e

lemma const (h : F.SlotLaw)
    (c : ∀ x : S.Flag A, x.Bounded → u A (fun _ => x) = F.board.play x) (x : S.Flag A) :
    v A (fun _ => x) = F.board.play x := by
  have iso : Isometry (F.board.play : S.Flag A → _) :=
    Isometry.of_dist_eq fun _ _ => by rw [Screen.dist_play, h.board_rank, one_mul]
  have l₁ := ((e.cont A).tendsto _).comp (limit (p:=p) (fun _ => x))
  have l₂ := (iso.continuous.tendsto _).comp x.tendsto_clip_symm
  refine tendsto_nhds_unique (l₁.congr' ?_) l₂
  refine .of_forall (fun t => ?_)
  exact (e.agree A (pool_trim _ t)).trans (c _ (Score.bounded_clip ..))

lemma run {B} (q : Port A B)
    (c : ∀ x ∈ Pool S p A, u B (fun i => S.run q (x i)) = F.board.run q (u A x))
    (x : p.pane → S.Flag A) :
    v B (fun i => S.run q (x i)) = F.board.run q (v A x) := by
  have t : Tendsto (fun t i => S.run q (trim x t i)) atTop (𝓝 (fun i => S.run q (x i))) :=
    tendsto_pi_nhds.mpr (fun i =>
      ((S.isometry_run q).continuous.tendsto _).comp (x i).tendsto_clip_symm)
  have l₁ := ((e.cont B).tendsto _).comp t
  have l₂ := ((F.board.isometry_run q).continuous.tendsto _).comp
    (((e.cont A).tendsto _).comp (limit x))
  refine tendsto_nhds_unique (l₁.congr' ?_) l₂
  refine .of_forall (fun t => ?_)
  simp only [Function.comp_apply]
  rw [e.agree B (fun i => S.run_bounded q (pool_trim x t i)), e.agree A (pool_trim x t)]
  exact c _ (pool_trim x t)

lemma add {B C} (q : Port A C) (r : Port B C)
    (c : ∀ x ∈ Pool S p A, ∀ y ∈ Pool S p B,
      u C (fun i => S.run q (x i) + S.run r (y i)) =
        F.board.run q (u A x) + F.board.run r (u B y))
    (x : p.pane → S.Flag A) (y : p.pane → S.Flag B) :
    v C (fun i => S.run q (x i) + S.run r (y i)) =
      F.board.run q (v A x) + F.board.run r (v B y) := by

  have t : Tendsto (fun t i => S.run q (trim x t i) + S.run r (trim y t i)) atTop
      (𝓝 (fun i => S.run q (x i) + S.run r (y i))) :=
    tendsto_pi_nhds.mpr (fun i => plus
      (((S.isometry_run q).continuous.tendsto _).comp (x i).tendsto_clip_symm)
      (((S.isometry_run r).continuous.tendsto _).comp (y i).tendsto_clip_symm))
  have l₁ := ((e.cont C).tendsto _).comp t
  have l₂ := plus
    (((F.board.isometry_run q).continuous.tendsto _).comp
      (((e.cont A).tendsto _).comp (limit x)))
    (((F.board.isometry_run r).continuous.tendsto _).comp
      (((e.cont B).tendsto _).comp (limit y)))
  refine tendsto_nhds_unique (l₁.congr' ?_) l₂
  refine .of_forall (fun t => ?_)
  simp only [Function.comp_apply]
  have h : (fun i => S.run q (trim x t i) + S.run r (trim y t i)) ∈ Pool S p C :=
    fun i => Score.Bounded.add (S.run_bounded q (pool_trim x t i)) (S.run_bounded r (pool_trim y t i))
  rw [e.agree C h, e.agree A (pool_trim x t), e.agree B (pool_trim y t)]
  exact c _ (pool_trim x t) _ (pool_trim y t)

end Extends

end
end OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.BrakeFluid

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.BrakeFluid

section
variable {T : Type} [CompleteLattice T] [Ranked T] [CutOK T] {f : Score2 T}

def needle (x : T) (t : ℝ) : Score2 T := Score2.ind x ⊓ Score2.constant t

lemma ge_needle (x : T) {t : ℝ} (h : t ∈ Set.Icc 0 1) (r : ℝ) :
    (needle x t).ge r = if r ≤ 0 then ⊤ else if r ≤ t then x else ⊥ := by
  obtain ⟨h₀,h₁⟩ := h
  simp [needle]
  split_ifs <;> simp <;> linarith

lemma needle_at (x : T) {t : ℝ} (h : t ∈ Set.Ioc 0 1) :
    (needle x t).ge t = x := by simp [ge_needle x ⟨h.1.le,h.2⟩, h.1.not_ge]

lemma needle_le {t : ℝ} (hf : f.InRange 0 1) (h : t ∈ Set.Icc 0 1) :
    needle (f.ge t) t ≤ f := by
  intro r
  rw [ge_needle _ h]
  split
  · exact (hf.ge_eq_top (by assumption)).ge
  split
  · exact f.ge_antitone (by assumption)
  exact bot_le

private lemma fine_aux (hf : f.InRange 0 1) (s : Finset ℝ) :
    ∃ g : Score2 T, Score2.constant 0 ≤ g ∧ g ≤ f ∧
      (Set.range g.ge).Finite ∧ ∀ t ∈ s, t ∈ Set.Ioc 0 1 → f.ge t ≤ g.ge t := by
  induction s using Finset.induction with
  | empty =>
    refine ⟨Score2.constant 0, le_rfl, hf.1, ?_, by simp⟩
    refine (Set.finite_singleton ⊥).insert ⊤ |>.subset ?_
    rintro _ ⟨t,rfl⟩
    by_cases h : t ≤ 0 <;> simp [h]
  | @insert t s _ ih =>
    obtain ⟨g,hg,hgf,hfin,hat⟩ := ih
    by_cases ht : t ∈ Set.Ioc 0 1
    · have ht' : t ∈ Set.Icc 0 1 := ⟨ht.1.le,ht.2⟩
      refine ⟨g ⊔ needle (f.ge t) t, le_sup_of_le_left hg,
        sup_le hgf (needle_le hf ht'), ?_, ?_⟩
      · refine (hfin.image2 (· ⊔ ·)
          (((Set.finite_singleton (f.ge t)).insert ⊥).insert ⊤)).subset ?_
        rintro _ ⟨r,rfl⟩
        simp only [Score2.toScore_sup, Score.ge_sup]
        apply Set.mem_image2_of_mem
        · exact Set.mem_range_self _
        rw [ge_needle _ ht']
        split_ifs <;> simp

      · intro r hr hr'
        simp only [Score2.toScore_sup,Score.ge_sup]
        rcases Finset.mem_insert.mp hr with rfl|hr
        · exact le_sup_of_le_right (needle_at _ ht).ge
        exact le_sup_of_le_left (hat r hr hr')
    · refine ⟨g,hg,hgf,hfin,?_⟩
      intro r hr hr'
      rcases Finset.mem_insert.mp hr with rfl|hr
      · exact False.elim (ht hr')
      exact hat r hr hr'

lemma fine (hf : f.InRange 0 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Score2 T, Score2.constant 0 ≤ g ∧ g ≤ f ∧ (Set.range g.ge).Finite ∧ f ≤ g.addConst ε := by
  obtain ⟨g,hg,hgf,hfin,hat⟩ :=
    fine_aux hf ((Finset.range (⌊1/ε⌋₊+1)).image (fun n : ℕ => n*ε))
  refine ⟨g,hg,hgf,hfin,?_⟩
  intro t
  simp only [Score2.toScore_addConst, Score.ge_addConst]
  rcases lt_or_ge 1 t with h|h
  · rw [hf.ge_eq_bot h]; exact bot_le
  rcases le_or_gt t ε with a|a
  · exact le_trans (by simp [a]) (hg (t-ε))
  let n := ⌊t/ε⌋₊
  have up : (n:ℝ)*ε ≤ t := (le_div_iff₀ hε).mp (Nat.floor_le (div_nonneg (hε.trans a).le hε.le))
  have dn : t-ε < (n:ℝ)*ε := by
    linarith [(div_lt_iff₀ hε).mp (Nat.lt_floor_add_one (t/ε))]

  refine (f.ge_antitone up).trans ((hat _ ?_ ⟨by linarith,up.trans h⟩).trans (g.ge_antitone dn.le))
  exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le
    (Nat.floor_mono ((div_le_div_iff_of_pos_right hε).mpr h))))

end
end OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.BrakeFluid

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.BrakeFluid
open Tiles
variable {K : Sky} {S : Static} {F : Surface K S}
variable {L : Shape K} {p : Pixel L} {A B C : Alphabet}

lemma paint_mono (h : F.SlotLaw) :
    Monotone (p.paint F (A:=A)) := fun _ _ e =>
  inf_eq_left.mp (by rw [← paint_meet h, inf_eq_left.mpr e])

lemma sum_mono {T : Type} [CompleteLattice T] [Ranked T] [CutOK T]
    {x y a b : Score2 T} (h : x ≤ y) (g : a ≤ b) : x+a ≤ y+b := by
  refine Score.le_iff_gt.mpr (fun t => ?_)
  rw [Score2.toScore_add,Score2.toScore_add,Score.gt_add,Score.gt_add]
  exact iSup₂_mono fun _ _ => inf_le_inf (h _) (g _)

lemma sum_rk {T : Type} [CompleteLattice T] [Ranked T] [CutOK T] (x y : Score2 T) :
    rk (x+y) = rk x + rk y :=
  Score.mean_add x.l2.l1 y.l2.l1

structure Binary (F : Surface K S) (p : Pixel L)
    (u : ∀ A, (p.pane → S.Flag A) → F.board.Flag A) : Prop where
  mono (A : Alphabet) : Monotone (u A)
  rank {A : Alphabet} {x : p.pane → S.Flag A} : (∀ i, (x i).InRange 0 1) → rk (u A x) = rk (p.paint F x)

lemma refine_fine (h : F.SlotLaw) (hl : 0 < L.mass)
    {s : ℝ} (hs : s ≤ 1)
    {x : p.pane → S.Flag A} (hx : ∀ i, (x i).InRange 0 s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ y ≤ x, (∀ i, (y i).InRange 0 s) ∧ (∀ i, (Set.range (y i).ge).Finite) ∧
      rk (p.paint F x) ≤ rk (p.paint F y) + ε := by
  choose y hn hy hf hup using fun i => fine ((hx i).mono le_rfl hs) hε
  refine ⟨y,hy,fun i => ⟨hn i,le_trans (b := (x i).toScore) (hy i) (hx i).2⟩,hf,?_⟩
  refine (rk_mono (paint_mono h hup)).trans_eq ?_
  rw [paint_shift h, Score2.rk_eq, Score2.rk_eq, Score2.mean_addConst,
    Rack.rk_top, (h.slot_rank L).mpr hl, one_mul]

lemma through {T : Type} [Lattice T] [Ranked T]
    (x y : T) (e : rk x = rk y)
    (h : ∀ ε : ℝ, 0 < ε → ∃ z, z ≤ x ∧ z ≤ y ∧ rk y ≤ rk z + ε) :
    x = y := by
  have k : rk y ≤ rk (x ⊓ y) := by
    refine le_of_forall_pos_le_add (fun ε hε => ?_)
    obtain ⟨z,hx,hy,hz⟩ := h ε hε
    linarith [rk_mono (le_inf hx hy)]
  exact (eq_of_le_of_rk_ge inf_le_left (e.trans_le k)).symm.trans
    (eq_of_le_of_rk_ge inf_le_right k)

def Swap (F : Surface K S)
    (p : Pixel L) (u : ∀ A, (p.pane → S.Flag A) → F.board.Flag A)
    (q : Port A C) (r : Port B C) (x : p.pane → S.Flag A) (y : p.pane → S.Flag B) : Prop :=
  u C (fun i => S.run q (x i) + S.run r (y i)) =
    F.board.run q (u A x) + F.board.run r (u B y)

lemma run_rk (R : Rack) (q : Port A C) (x : R.Flag A) :
    rk (R.run q x) = rk x := R.mean_run ..

lemma Binary.add {u : ∀ A, (p.pane → S.Flag A) → F.board.Flag A}
    (e : Binary F p u) (h : F.SlotLaw) (hl : 0 < L.mass)
    (q : Port A C) (r : Port B C) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t ≤ 1)
    (fin : ∀ (x : p.pane → S.Flag A) (y : p.pane → S.Flag B),
      (∀ i, (x i).InRange 0 s) → (∀ i, (y i).InRange 0 t) →
      (∀ i, (Set.range (x i).ge).Finite) → (∀ i, (Set.range (y i).ge).Finite) →
      Swap F p u q r x y)
    (x : p.pane → S.Flag A) (y : p.pane → S.Flag B)
    (hx : ∀ i, (x i).InRange 0 s) (hy : ∀ i, (y i).InRange 0 t) :
    Swap F p u q r x y := by
  have hs' : s ≤ 1 := by linarith
  have ht' : t ≤ 1 := by linarith
  have rt := e.rank (fun i => (hx i).mono le_rfl hs')
  have rt' := e.rank (fun i => (hy i).mono le_rfl ht')
  apply through
  · rw [e.rank, p.paint_add h, p.paint_run h, p.paint_run h]
    · rw [sum_rk,run_rk,run_rk,sum_rk,run_rk,run_rk,rt,rt']
    · intro i
      exact ((S.run_inRange q (hx i)).add (S.run_inRange r (hy i))).mono (by simp) hst

  intro ε hε
  obtain ⟨a,ha,ha',ha'',ra⟩ := refine_fine h hl hs' hx (half_pos hε)
  obtain ⟨b,hb,hb',hb'',rb⟩ := refine_fine h hl ht' hy (half_pos hε)
  refine ⟨F.board.run q (u A a) + F.board.run r (u B b), ?_, ?_, ?_⟩
  · rw [← fin a b ha' hb' ha'' hb'']
    exact e.mono _ (fun i => sum_mono (S.run_mono q (ha i)) (S.run_mono r (hb i)))
  · exact sum_mono (F.board.run_mono q (e.mono _ ha)) (F.board.run_mono r (e.mono _ hb))
  · rw [sum_rk,run_rk,run_rk,sum_rk,run_rk,run_rk,rt,rt',
      e.rank (fun i => (ha' i).mono le_rfl hs'), e.rank (fun i => (hb' i).mono le_rfl ht')]
    linarith

lemma Binary.diag {u : ∀ A, (p.pane → S.Flag A) → F.board.Flag A}
    (e : Binary F p u) (h : F.SlotLaw) (hl : 0 < L.mass)
    (cst : ∀ t ∈ Set.Icc (0:ℝ) 1, u A (fun _ => Score2.constant t) = Score2.constant t)
    (ind : ∀ x : S.Cut A, u A (fun _ => Score2.ind x) = F.board.play (Score2.ind x))
    (x : S.Flag A) (hx : x.InRange 0 1) : u A (fun _ => x) = F.board.play x := by
  have diag {y : S.Flag A} (hy : y.InRange 0 1) :
      rk (u A (fun _ => y)) = rk (F.board.play y) := by
    rw [e.rank (fun _ => hy), p.paint_const h]
    simp [Score2.rk_eq,h.board_rank,(h.slot_rank L).mpr hl]
  have thin {t : ℝ} (ht : t ∈ Set.Ioc 0 1) (z : S.Cut A) :
      u A (fun _ => needle z t) = F.board.play (needle z t) := by
    have hz : (needle z t).InRange 0 1 :=
      Score.InRange.inf (Score.inRange_ind _) ⟨Score.constant_mono ht.1.le,Score.constant_mono ht.2⟩
    apply eq_of_le_of_rk_ge _ (diag hz).ge
    unfold needle
    rw [Screen.play_inf,Screen.play_constant]
    exact le_inf
      (le_trans (e.mono A (fun _ => inf_le_left)) (ind z).le)
      (le_trans (e.mono A (fun _ => inf_le_right)) (cst _ ⟨ht.1.le,ht.2⟩).le)

  refine (eq_of_le_of_rk_ge ?_ (diag hx).le).symm
  intro t
  rcases le_or_gt t 0 with ht|ht
  · have hle := e.mono A (show (fun _ => Score2.constant 0) ≤ (fun _ => x) from fun _ => hx.1)
    rw [cst 0 (by simp)] at hle
    exact le_trans (by simp [ht]) (hle t)
  rcases lt_or_ge 1 t with ht'|ht'
  · rw [(F.board.play_inRange hx).ge_eq_bot ht']
    exact bot_le
  have hy := e.mono A (fun _ => needle_le hx ⟨ht.le,ht'⟩)
  rw [thin ⟨ht,ht'⟩] at hy
  have hz := hy t
  rwa [Screen.ge_play, ← needle_at (x.ge t) ⟨ht,ht'⟩, ← Screen.ge_play]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.BrakeFluid
