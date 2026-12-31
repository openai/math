module

public import OAI.NumberTheory.Langlands.WireSys.Flag
public import OAI.NumberTheory.Langlands.Junction
import OAI.NumberTheory.Langlands.WireSys.FlagOps
import OAI.NumberTheory.Langlands.Score.RankedLaw
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.Score.ConstLaw

/-!
# Matched flags across junctions

Suppose flags match if their laws agree eventually, and all (individual)
thresholds are related. This notion is stable under independent tensor
product. Though cut relation needn't be uniform in the threshold, the
supremum of rectangles for a product threshold can be handled via finite
subsets and rank.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.Junction
open Filter _root_.Topology
open scoped Ac RankMetric

variable {C : Ac} [Tensor C] {I : Type*}
  {S : WireSys C} {T : I → WireSys C} {X Y : C}
  {g : S.Junction T} {U : UFrame I}

private theorem dist_eq {L : Type*} [Lattice L] [Ranked L] [MetricSpace L] [RankMetric L]
    {x y : L} (h : x ≤ y ∨ y ≤ x) : dist x y = |rk x - rk y| := by
  rcases h with h | h
  · rw [dist_eq_rdist, rdist_of_le h, abs_sub_comm, ← rdist_of_le h, ← dist_eq_rdist,
      abs_of_nonneg dist_nonneg]
  rw [← rdist_of_le h, ← dist_eq_rdist, abs_of_nonneg dist_nonneg, dist_comm]

theorem Valid.of_approx (h : g.Valid U) {p : S.pred X} {y : ∀ i, (T i).pred X}
    (hr : Tendsto (fun i => rk (y i)) U.f (𝓝 (rk p)))
    (ha : ∀ ε : ℝ, 0 < ε →
      ∃ q x, dist p q < ε ∧ g.rel q x ∧
        ∀ᶠ i in U.f, x i ≤ y i ∨ y i ≤ x i) :
    g.rel p y := by
  obtain ⟨z, hz⟩ := h.lifts p
  refine h.close hz (Metric.tendsto_nhds.mpr (fun ε hε => ?_))
  obtain ⟨q, x, hd, hx, he⟩ := ha (ε/2) (half_pos hε)
  have hd' : |rk q - rk p| < ε/2 :=
    lt_of_le_of_lt (abs_rk_sub_le_rdist q p) (by rwa [← dist_eq_rdist, dist_comm])
  filter_upwards [(h.tendsto_dist hz hx).eventually (gt_mem_nhds hd),
    ((h.rank hx).sub hr).abs.eventually (gt_mem_nhds hd'), he] with i h₁ h₂ hxy
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  apply lt_of_le_of_lt (dist_triangle _ (x i) _)
  rw [dist_eq hxy]
  exact (add_lt_add h₁ h₂).trans_eq (add_halves _)

variable [S.Complete]

theorem Valid.of_iSup (h : g.Valid U)
    {ι : Type*} {p : ι → S.pred X} {y : ∀ i, (T i).pred X}
    (hr : Tendsto (fun i => rk (y i)) U.f (𝓝 (rk (⨆ j, p j))))
    (hp : ∀ j, ∃ x, g.rel (p j) x ∧ ∀ᶠ i in U.f, x i ≤ y i) :
    g.rel (⨆ j, p j) y := by
  classical
  refine h.of_approx hr (fun ε hε => ?_)
  have ht : Tendsto (fun s : Finset ι => s.sup p) atTop (𝓝 (⨆ j, p j)) := by
    have e : (⨆ j, p j) = ⨆ s : Finset ι, s.sup p :=
      le_antisymm (iSup_le fun j => le_iSup_of_le {j} (by simp))
        (iSup_le fun _ => Finset.sup_le fun j _ => le_iSup p j)
    rw [e]
    exact tendsto_atTop_iSup (fun _ _ => Finset.sup_mono)
  obtain ⟨s, hs⟩ := (Metric.tendsto_nhds.mp ht ε hε).exists
  have hx (s : Finset ι) : ∃ x, g.rel (s.sup p) x ∧ ∀ᶠ i in U.f, x i ≤ y i := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty]
      exact ⟨_, h.bot, .of_forall fun _ => bot_le⟩
    | @insert j _ _ ih =>
      rw [Finset.sup_insert]
      obtain ⟨_, hx, hx'⟩ := hp j
      obtain ⟨_, hu, hu'⟩ := ih
      exact ⟨_, h.sup hx hu, hx'.mp (hu'.mono fun _ hu' hx' => sup_le hx' hu')⟩
  obtain ⟨x, hx, hx'⟩ := hx s
  exact ⟨_, x, (dist_comm ..).trans_lt hs, hx, hx'.mono (fun _ => Or.inl)⟩

variable [∀ i, (T i).Complete]

structure Matched (g : S.Junction T) (U : UFrame I)
    (x : S.Flag X) (y : ∀ i, (T i).Flag X) : Prop where
  ge (t : ℝ) : g.rel (x.ge t) (fun i => (y i).ge t)
  law : ∀ᶠ i in U.f, (y i).law = x.law

namespace Matched

variable {a : S.Flag X} {x : ∀ i, (T i).Flag X} (h : g.Valid U)

private theorem rank_gt (hl : ∀ᶠ i in U.f, (x i).law = a.law) (t : ℝ) :
    Tendsto (fun i => rk ((x i).gt t)) U.f (𝓝 (rk (a.gt t))) :=
  tendsto_const_nhds.congr' (hl.mono fun i hi => by
    beta_reduce
    rw [← Score.law_real_Ioi, ← Score.law_real_Ioi, hi])

include h

theorem gt (ha : g.Matched U a x) (t : ℝ) :
    g.rel (a.gt t) (fun i => (x i).gt t) := by
  refine h.of_approx (rank_gt ha.law t) (fun ε hε => ?_)
  obtain ⟨u, hdist, hu⟩ :=
    ((Metric.tendsto_nhds.mp (a.tendsto_ge_right t) ε hε).and self_mem_nhdsWithin).exists
  exact ⟨_, _, (dist_comm ..).trans_lt hdist, ha.ge u,
    .of_forall fun i => Or.inl ((x i).ge_le_gt hu)⟩

theorem of_gt (hl : ∀ᶠ i in U.f, (x i).law = a.law)
    (ht : ∀ t, g.rel (a.gt t) (fun i => (x i).gt t)) :
    g.Matched U a x := by
  refine ⟨fun t => h.of_approx ?_ (fun ε hε => ?_), hl⟩
  · exact tendsto_const_nhds.congr' (hl.mono fun i hi => by
      beta_reduce
      rw [← Score.law_real_Ici, ← Score.law_real_Ici, hi])
  obtain ⟨u, hdist, hu⟩ :=
    ((Metric.tendsto_nhds.mp (a.tendsto_gt_left t) ε hε).and self_mem_nhdsWithin).exists
  exact ⟨_, _, (dist_comm ..).trans_lt hdist, ht u,
    .of_forall fun i => Or.inr ((x i).ge_le_gt hu)⟩

theorem tensor [S.Independent] [∀ i, (T i).Independent]
    (ha : g.Matched U a x)
    {b : S.Flag Y} {y : ∀ i, (T i).Flag Y}
    (hb : g.Matched U b y) :
    g.Matched U (S.tensor a b) (fun i => (T i).tensor (x i) (y i)) := by
  have hl : ∀ᶠ i in U.f, ((T i).tensor (x i) (y i)).law = (S.tensor a b).law := by
    filter_upwards [ha.law, hb.law] with i hx hy
    rw [WireSys.score_tensor, S.score_tensor,
      IndepPair.law_tensor, IndepPair.law_tensor, hx, hy]
  refine of_gt h hl (fun t => ?_)
  have hr := rank_gt (x := fun i => (T i).tensor (x i) (y i)) hl t
  rw [S.score_tensor, IndepPair.gt_tensor_left] at hr ⊢
  refine h.of_iSup hr (fun u => ?_)
  refine ⟨_, h.rect (ha.gt h _) (hb.ge u), .of_forall fun i => ?_⟩
  rw [WireSys.score_tensor, IndepPair.gt_tensor_left]
  exact le_iSup (fun u => ((T i).pair X Y).rect ((x i).gt (t-u)) ((y i).ge u)) u

theorem trans (ha : g.Matched U a x) (e : IsoA X Y) :
    g.Matched U (S.trans e a) (fun i => (T i).trans e (x i)) where
  ge t := h.map e.hom (ha.ge t)
  law := by
    filter_upwards [ha.law] with i hx
    simp [WireSys.trans, hx]

theorem zero (hm : ∀ᶠ i in U.f, (T i).mass X = S.mass X) :
    g.Matched U (0 : S.Flag X) (fun _ => 0) where
  ge t := by
    by_cases ht : t ≤ 0
    · simpa [Score.zero_def, Score.ge_constant, ht] using h.top (X := X)
    · simpa [Score.zero_def, Score.ge_constant, ht] using h.bot (X := X)
  law := by
    filter_upwards [hm] with i hi
    simp [Score.law_zero, hi]

omit h in
theorem mass (ha : g.Matched U a x) :
    ∀ᶠ i in U.f, (T i).mass X = S.mass X := by
  filter_upwards [ha.law] with i hi
  simpa using congrArg (fun μ : MeasureTheory.Measure ℝ => μ.real Set.univ) hi

theorem scale (ha : g.Matched U a x) (r : ℝ) (hr : 0 ≤ r) :
    g.Matched U (a.scale r) (fun i => (x i).scale r) := by
  rcases hr.eq_or_lt with rfl | hr'
  · have ea : a.scale 0 = 0 := Score2.toScore_injective (Score.scale_zero _)
    have ex (i : I) : (x i).scale 0 = 0 := Score2.toScore_injective (Score.scale_zero _)
    simp only [ea, ex]
    exact zero h ha.mass
  constructor
  · simpa only [Score2.toScore_scale, Score.ge_scale _ hr'] using fun t => ha.ge (t/r)
  · filter_upwards [ha.law] with i hi
    rw [Score2.toScore_scale, Score2.toScore_scale,
      ((x i).realizes.scale hr).law, (a.realizes.scale hr).law,
      Score.law_grid, Score.law_grid, hi]

end Matched
end OAI.NumberTheory.Langlands.WireSys.Junction
