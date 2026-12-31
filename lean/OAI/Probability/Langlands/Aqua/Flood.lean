module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OAI.CategoryTheory.Langlands.SingularAPI
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import OAI.NumberTheory.Langlands.Score.Bounds

/-! Call convergence by monotone function integrals. -/

public section

namespace OAI.Probability.Langlands.Aqua

open Filter MeasureTheory _root_.Topology Set

theorem tendsto_interval_antitone
    {I : Type*} {l : Filter I} {p : I → ℝ → ℝ} {q : ℝ → ℝ}
    (hp : ∀ i, Antitone (p i)) (hq : Antitone q)
    (h : Dense {x | Tendsto (fun i ↦ p i x) l (𝓝 (q x))}) (a b : ℝ) :
    Tendsto (fun i ↦ ∫ x in a..b, p i x) l (𝓝 (∫ x in a..b, q x)) := by
  obtain ⟨s, conv, count, dense⟩ := h.exists_countable_dense_subset
  let : Countable s := count.to_subtype
  let f := ⨅ x : s, comap (fun i ↦ p i x) (𝓝 (q x))
  have small : l ≤ f := le_iInf fun x ↦ map_le_iff_le_comap.mp (conv x.2)
  have pt (x) (hx : x ∈ s) : Tendsto (fun i ↦ p i x) f (𝓝 (q x)) :=
    map_le_iff_le_comap.mpr (iInf_le _ (⟨x, hx⟩ : s))
  have good (x) (hx : ContinuousAt q x) : Tendsto (fun i ↦ p i x) f (𝓝 (q x)) := by
    apply tendsto_order.2
    constructor <;> intro u hu
    · obtain ⟨a', b', hx', mem⟩ := mem_nhds_iff_exists_Ioo_subset.mp
          (hx (Ioi_mem_nhds hu))
      obtain ⟨y, ys, yl, yr⟩ := dense.exists_between hx'.2
      have hi : u < q y := mem ⟨hx'.1.trans yl, yr⟩
      filter_upwards [(pt y ys).eventually (lt_mem_nhds hi)] with i h
      exact lt_of_lt_of_le h (hp i yl.le)

    · obtain ⟨a', b', hx', mem⟩ := mem_nhds_iff_exists_Ioo_subset.mp
          (hx (Iio_mem_nhds hu))
      obtain ⟨y, ys, yl, yr⟩ := dense.exists_between hx'.1
      have hi : q y < u := mem ⟨yl, yr.trans hx'.2⟩
      filter_upwards [(pt y ys).eventually (gt_mem_nhds hi)] with i h
      exact (hp i yr.le).trans_lt h
  obtain ⟨r, rs, hr⟩ := dense.exists_lt (min a b)
  obtain ⟨t, ts, ht⟩ := dense.exists_gt (max a b)
  refine Tendsto.mono_left ?_ small
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ |q r| + |q t| + 1)
  · exact .of_forall fun i ↦ (hp i).measurable.aestronglyMeasurable
  · have hi : ∀ᶠ i in f, p i r < q r + 1 :=
      (pt r rs).eventually (gt_mem_nhds (by linarith))
    have lo : ∀ᶠ i in f, q t - 1 < p i t :=
      (pt t ts).eventually (lt_mem_nhds (by linarith))
    filter_upwards [hi, lo] with i h₁ h₂
    exact .of_forall fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · linarith [hp i (hx.2.trans ht.le), neg_abs_le (q t), abs_nonneg (q r)]
      · linarith [hp i (hr.trans hx.1).le, le_abs_self (q r), abs_nonneg (q t)]
  · exact intervalIntegrable_const
  · have : ∀ᵐ x, ContinuousAt q x := hq.countable_not_continuousAt.measure_zero volume
    exact this.mono fun x hx _ ↦ good x hx

end OAI.Probability.Langlands.Aqua
end

@[expose] public section

namespace OAI.Probability.Langlands.Aqua

open CategoryTheory.Langlands NumberTheory.Langlands

open Filter MeasureTheory _root_.Topology Set

noncomputable section
variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {X Y : C}
    (F : Score (Sb X)) (G : Score (Sb Y)) (f : Mor X Y) (t : ℝ)

def crest (x : ℝ) : ℝ := rk (f.push (F.ge x) ⊔ G.ge (x-t))
def pool (x : ℝ) : ℝ := rk (G.ge (x-t))

theorem crest_anti : Antitone (crest F G f t) :=
  fun _ _ e ↦ rk_mono (sup_le_sup (f.push_mono (F.ge_antitone e))
    (G.ge_antitone (sub_le_sub e le_rfl)))
theorem pool_anti : Antitone (pool G t) :=
  fun _ _ e ↦ rk_mono (G.ge_antitone (sub_le_sub e le_rfl))

private theorem outside {a b c d A B : ℝ} (hf : F.InRange a b) (hg : G.InRange c d)
    (ha : A ≤ c+t) (hb : b ≤ B) (x) (hx : x ∉ Ioc A B) :
    gap (f.push (F.ge x)) (G.ge (x-t)) = 0 := by
  rw [gap_eq_zero]
  by_cases h : A < x
  · have hi : B < x := lt_of_not_ge (fun e ↦ hx ⟨h, e⟩)
    have hle := hf.2 x
    rw [Score.ge_constant, ite_eq_right (hb.trans_lt hi).not_ge, le_bot_iff] at hle
    simp [hle]
  · have eq : G.ge (x-t) = ⊤ :=
      (G.ge_eq_top _).mpr ((Score.constant_mono (by linarith)).trans hg.1)
    rw [eq]; exact le_top

private theorem flood [SingAPI C] {a b c d A B : ℝ} (hf : F.InRange a b) (hg : G.InRange c d)
    (ha : A ≤ c+t) (hb : b ≤ B) (hab : A ≤ B) :
    singCall F G f t = (∫ x in A..B, crest F G f t x) - ∫ x in A..B, pool G t x := by
  have hf' : F.Bounded := ⟨_, _, hf⟩
  have hg' : G.Bounded := ⟨_, _, hg⟩
  rw [singCall_integral hf'.l2.l1 hg'.l2.l1, ← intervalIntegral.integral_sub
    ((crest_anti ..).intervalIntegrable) ((pool_anti ..).intervalIntegrable),
    intervalIntegral.integral_of_le hab,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (outside F G f t hf hg ha hb)]
  simp [gap_eq, crest, pool]

variable {I : Type*} {l : Filter I} {D : I → Ac}
  [∀ i, Abel (D i)] [∀ i, Measured (D i)] [∀ i, LengthComplete (D i)]
  {X' Y' : ∀ i, D i} (F' : ∀ i, Score (Sb (X' i))) (G' : ∀ i, Score (Sb (Y' i)))
  (f' : ∀ i, Mor (X' i) (Y' i))

theorem flood_limit [SingAPI C] [∀ i, SingAPI (D i)] {a b c d : ℝ}
    (hf : F.InRange a b) (hg : G.InRange c d)
    (hf' : ∀ᶠ i in l, (F' i).InRange a b)
    (hg' : ∀ᶠ i in l, (G' i).InRange c d)
    (hs : Dense {x |
      Tendsto (fun i ↦ crest (F' i) (G' i) (f' i) t x) l (𝓝 (crest F G f t x)) ∧
      Tendsto (fun i ↦ pool (G' i) t x) l (𝓝 (pool G t x))}) :
    Tendsto (fun i ↦ singCall (F' i) (G' i) (f' i) t) l (𝓝 (singCall F G f t)) := by
  rw [flood F G f t hf hg (min_le_left _ b) le_rfl (min_le_right ..)]
  have u := tendsto_interval_antitone
    (fun i ↦ crest_anti (F' i) (G' i) (f' i) t) (crest_anti ..)
    (hs.mono fun _ h ↦ h.1)
  have v := tendsto_interval_antitone (fun i ↦ pool_anti (G' i) t) (pool_anti ..)
    (hs.mono fun _ h ↦ h.2)
  apply ((u ..).sub (v ..)).congr'

  filter_upwards [hf', hg'] with i hi ki
  exact (flood _ _ _ t hi ki (min_le_left _ b) le_rfl (min_le_right ..)).symm

end
end OAI.Probability.Langlands.Aqua
end
