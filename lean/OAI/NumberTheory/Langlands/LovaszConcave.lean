module

import Mathlib.MeasureTheory.Function.L2Space
public import OAI.NumberTheory.Langlands.Degree.LovaszUSC
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.Ramp.RampUncross
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Superadditivity by uncrossing

Supermodularity of a degree with its shift rule implies concavity by
repeatedly uncrossing (with various offsets) in a common grid so both
flags converge to the midpoint. The method with ramps also works for
unbounded flags.
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory
namespace OAI.NumberTheory.Langlands

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

namespace Grid.Realizes

variable {Ω : Type*} [Preorder Ω] [MeasurableSpace Ω] {G : Grid Ω L}
  {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]

omit [CutOK L] in
theorem mem_Icc_iff {A B F : Score L} {a b f}
    (rf : G.Realizes F f) (ra : G.Realizes A a) (rb : G.Realizes B b) :
    F ∈ Set.Icc A B ↔ ∀ᵐ ω ∂G.law, f ω ∈ Set.Icc (a ω) (b ω) := by
  simp only [Set.mem_Icc, ra.le_iff rf, rf.le_iff rb, eventually_and]
  rfl

omit [CutOK L] in
theorem mem_Icc_of_tendsto [l.NeBot] {A B F : Score L} {Y : ι → Score L} {a b f}
    {y : ι → Ω → ℝ} (rf : G.Realizes F f) (ra : G.Realizes A a) (rb : G.Realizes B b)
    (rY : ∀ i, G.Realizes (Y i) (y i))
    (h : ∀ᵐ ω ∂G.law, Tendsto (fun i => y i ω) l (𝓝 (f ω)))
    (hy : ∀ i, Y i ∈ Set.Icc A B) :
    F ∈ Set.Icc A B := by
  obtain ⟨s, hs⟩ := exists_seq_tendsto l
  rw [rf.mem_Icc_iff ra rb]
  filter_upwards [h, ae_all_iff.mpr fun n => ((rY _).mem_Icc_iff ra rb).mp (hy (s n))]
    with ω hω hys
  exact isClosed_Icc.mem_of_tendsto (hω.comp hs) (.of_forall hys)

theorem tendsto_of_mem_Icc [l.NeBot] {A B F : Score2 L} {Y : ι → Score2 L} {a b f}
    {y : ι → Ω → ℝ} (rf : G.Realizes F f) (ra : G.Realizes A a) (rb : G.Realizes B b)
    (rY : ∀ i, G.Realizes (Y i) (y i))
    (h : ∀ᵐ ω ∂G.law, Tendsto (fun i => y i ω) l (𝓝 (f ω)))
    (hy : ∀ i, Y i ∈ Set.Icc A B) :
    Tendsto Y l (𝓝 F) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [Score2.dist_eq, (rY _).d2 rf]
  rw [← Real.sqrt_zero, ← show ∫ _ : Ω, (0:ℝ) ∂G.law = 0 by simp]
  refine (tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun i =>
    (((rY i).meas.sub rf.meas).pow_const 2).aestronglyMeasurable)
    (.of_forall fun i => ?_) ((rb.memLp B.l2).sub (ra.memLp A.l2)).integrable_sq ?_).sqrt
  · have hf := rf.mem_Icc_of_tendsto ra rb rY h hy
    filter_upwards [((rY _).mem_Icc_iff ra rb).mp (hy i), (rf.mem_Icc_iff ra rb).mp hf]
      with ω hy' hf'
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq_le_sq]
    exact (abs_sub_le_iff.mpr ⟨sub_le_sub hy'.2 hf'.1, sub_le_sub hf'.2 hy'.1⟩).trans
      (le_abs_self _)
  · filter_upwards [h] with ω hω
    simpa using (hω.sub_const (f ω)).pow 2

end Grid.Realizes

namespace Score2

private theorem uncross_left {x y a b : Score2 L} (hx : x ∈ Set.Icc a b)
    (hy : y ∈ Set.Icc a b) {t : ℝ} (ht : 0 ≤ t) : x ⊓ y.addConst t ∈ Set.Icc a b := by
  refine ⟨le_inf hx.1 (hy.1.trans ?_), inf_le_left.trans hx.2⟩
  intro s
  rw [toScore_addConst, Score.ge_addConst]
  exact y.ge_antitone (sub_le_self _ ht)

private theorem uncross_right {x y a b : Score2 L} (hx : x ∈ Set.Icc a b)
    (hy : y ∈ Set.Icc a b) {t : ℝ} (ht : 0 ≤ t) : y ⊔ x.addConst (-t) ∈ Set.Icc a b := by
  refine ⟨hy.1.trans le_sup_left, sup_le hy.2 (le_trans ?_ hx.2)⟩
  intro s
  rw [toScore_addConst, Score.ge_addConst, sub_neg_eq_add]
  exact x.ge_antitone (le_add_of_nonneg_right ht)

private theorem midpoint_approach (P : Score2 L → Score2 L → Prop)
    (x y : Score2 L) (h : P x y)
    (hs : ∀ u v, P u v → P v u) :
    let I := Set.Icc (x ⊓ y) (x ⊔ y)
    let m := (x+y).scale (1/2)
    (∀ u ∈ I, ∀ v ∈ I, P u v → ∀ t ≥ 0,
        P (u ⊓ v.addConst t) (v ⊔ u.addConst (-t))) →
    m ∈ I ∧ ∃ a b : ℕ → Score2 L,
      Tendsto a atTop (𝓝 m) ∧ Tendsto b atTop (𝓝 m) ∧
      (∀ n, a n ∈ I) ∧ (∀ n, b n ∈ I) ∧ ∀ n, P (a n) (b n) := by
  intro I m hstep
  let G := x.pairGrid y
  let f (c : Ramp) (p : ℝ × ℝ) := p.1 + c (p.2 - p.1)
  have rx := x.realizes_fst y
  have ry := x.realizes_snd y
  let Q (c d : Ramp) := ∃ a b : Score2 L, G.Realizes a (f c) ∧ G.Realizes b (f d) ∧
    a ∈ I ∧ b ∈ I ∧ P a b
  have init : Q 0 .id :=
    ⟨x, y, by simpa [f], by simpa [f], ⟨inf_le_left, le_sup_left⟩,
      ⟨inf_le_right, le_sup_right⟩, h⟩
  have symm : ∀ c d, Q c d → Q d c := by
    rintro _ _ ⟨u, v, ru, rv, hu, hv, p⟩
    exact ⟨v, u, rv, ru, hv, hu, hs _ _ p⟩
  have step : ∀ c d, Q c d → ∀ t ≥ 0,
      Q (c ⊓ d.add t) (d ⊔ c.add (-t)) := by
    rintro _ _ ⟨u, v, ru, rv, hu, hv, p⟩ t ht
    refine ⟨_, _, ?_, ?_, uncross_left hu hv ht, uncross_right hu hv ht, hstep _ hu _ hv p _ ht⟩
    · simpa only [f, Ramp.inf_apply, Ramp.add_apply, add_min, ←add_assoc]
        using! ru.inf (rv.addConst t)
    · simpa only [f, Ramp.sup_apply, Ramp.add_apply, add_max, ←add_assoc]
        using! rv.sup (ru.addConst (-t))
  obtain ⟨c, d, q, hc, hd⟩ := Ramp.tendsto_midpoint_of_uncross Q step symm init
  choose a b ra rb ha hb p using q
  have rm : G.Realizes m (f ((0 : Ramp).mix .id (1/2))) := by
    convert! (rx.add ry).scale (by norm_num : (0 : ℝ) ≤ 1/2) using 1
    funext w
    unfold f
    rw [Ramp.mix_apply _ _ (by norm_num) (by norm_num), Ramp.zero_apply, Ramp.id_apply]
    ring
  have lc : ∀ᵐ p ∂G.law, Tendsto (fun n => f (c n) p) atTop
      (𝓝 (f ((0 : Ramp).mix .id (1/2)) p)) := ae_of_all _ fun _ => (hc _).const_add _
  refine ⟨rm.mem_Icc_of_tendsto (rx.inf ry) (rx.sup ry) ra lc ha, a, b, ?_, ?_, ha, hb, p⟩
  · exact rm.tendsto_of_mem_Icc (rx.inf ry) (rx.sup ry) ra lc ha
  · exact rm.tendsto_of_mem_Icc (rx.inf ry) (rx.sup ry) rb
      (ae_of_all _ fun _ => (hd _).const_add _) hb

private theorem superadd_at (f : Score2 L → EReal) (x y : Score2 L) (total : ℝ)
    (scale : f ((x+y).scale (1/2)) = ↑(1/2 : ℝ) * f (x+y)) :
    let I := Set.Icc (x ⊓ y) (x ⊔ y)
    (∀ u ∈ I, f u ≠ ⊤) →
    (∀ u ∈ I, ∀ a : ℕ → Score2 L, (∀ n, a n ∈ I) → Tendsto a atTop (𝓝 u) →
      limsup (fun n => f (a n)) atTop ≤ f u) →
    (∀ u ∈ I, ∀ t, f (u.addConst t) = f u + ↑(t*total)) →
    (∀ u ∈ I, ∀ v ∈ I, ∀ t,
        f u + f (v.addConst t) ≤ f (u ⊔ v.addConst t) + f (u ⊓ v.addConst t)) →
    f x + f y ≤ f (x+y) := by
  intro I hfin hu hs hm
  let P u v := f x + f y ≤ f u + f v
  have symm : ∀ u v, P u v → P v u := fun _ _ h => h.trans_eq (add_comm ..)
  have step : ∀ u ∈ I, ∀ v ∈ I, P u v → ∀ t ≥ 0,
      P (u ⊓ v.addConst t) (v ⊔ u.addConst (-t)) := by
    intro u iu v iv h t ht
    refine h.trans ?_
    have e : (v ⊔ u.addConst (-t)).addConst t = u ⊔ v.addConst t := by
      refine toScore_injective (Score.ext (funext fun s => ?_))
      simp [sup_comm]
    rw [← (EReal.addLECancellable_coe (t*total)).add_le_add_iff_right,
      add_assoc, ← hs _ iv, add_assoc, ← hs _ (uncross_right iu iv ht), e,
      add_comm (f (_ ⊓ _))]
    exact hm _ iu _ iv t
  obtain ⟨im, a, b, la, lb, ha, hb, h⟩ := midpoint_approach P x y le_rfl symm step
  have h₁ := hu _ im _ ha la
  have h₂ := hu _ im _ hb lb
  have h₃ := lt_top_iff_ne_top.mpr (hfin _ im)
  have hl : f x + f y ≤ limsup (fun n => f (a n) + f (b n)) atTop :=
    le_limsup_of_frequently_le (Frequently.of_forall h)
  refine ((hl.trans (EReal.limsup_add_le
    (.inr (h₂.trans_lt h₃).ne) (.inl (h₁.trans_lt h₃).ne))).trans
      (add_le_add h₁ h₂)).trans_eq ?_
  have hn : (0 : EReal) ≤ ↑(1/2 : ℝ) := EReal.coe_nonneg.mpr (by norm_num)
  rw [scale, ← EReal.right_distrib_of_nonneg hn hn, ← EReal.coe_add]
  norm_num

end Score2

theorem FlagDegree.superadd (d : FlagDegree L) (x y : Score2 L) :
    d x + d y ≤ d (x+y) :=
  Score2.superadd_at _ _ _ d.total (d.scale _ (by norm_num)) (fun _ _ => d.ne_top _)
    (fun _ _ _ _ h => (limsup_le_iff).mpr fun _ hr => h.eventually (d.usc _ _ hr))
    (fun _ _ => d.addConst _) (fun _ _ _ _ _ => d.supermod ..)

namespace Degree

variable (D : Degree L)

theorem lovasz_superadd_l2 (hD : D.hn.L2) {F G : Score L} (hF : F.L2) (hG : G.L2) :
    D.lovasz F + D.lovasz G ≤ D.lovasz (F + G) :=
  (D.flagDegree hD).superadd ⟨F, hF⟩ ⟨G, hG⟩

theorem lovasz_supermod_bounded {F G : Score L} (hF : F.Bounded) (hG : G.Bounded) :
    D.lovasz F + D.lovasz G ≤ D.lovasz (F ⊔ G) + D.lovasz (F ⊓ G) :=
  D.lovasz_supermod (D.admissible_of_bounded hF) (D.admissible_of_bounded hG)
    (D.admissible_of_bounded (hF.sup hG)) (D.admissible_of_bounded (hF.inf hG))

attribute [local irreducible] lovasz

theorem lovasz_superadd {F G : Score L} (hF : F.Bounded) (hG : G.Bounded) :
    D.lovasz F + D.lovasz G ≤ D.lovasz (F + G) := by
  let x : Score2 L := ⟨F, hF.l2⟩
  let y : Score2 L := ⟨G, hG.l2⟩
  obtain ⟨a, _, ha, _⟩ := hF.inf hG
  obtain ⟨_, b, _, hb⟩ := hF.sup hG
  have bound {u} (hu : u ∈ Set.Icc (x ⊓ y) (x ⊔ y)) : u.InRange a b :=
    ⟨ha.trans hu.1, le_trans (show u.toScore ≤ F ⊔ G from hu.2) hb⟩
  exact Score2.superadd_at (fun u => D.lovasz u) x y D.total
    (D.lovasz_scale (x+y).toScore (by norm_num))
    (fun _ hu => (D.admissible_of_bounded (bound hu).bounded).lovasz_ne_top)
    (fun _ hu _ h => D.limsup_lovasz_le_of_inRange (fun i => bound (h i)) (bound hu))
    (fun _ hu => D.lovasz_addConst (D.admissible_of_bounded (bound hu).bounded))
    (fun _ hu _ hv t =>
      D.lovasz_supermod_bounded (bound hu).bounded ((bound hv).bounded.addConst t))

end Degree
end OAI.NumberTheory.Langlands
