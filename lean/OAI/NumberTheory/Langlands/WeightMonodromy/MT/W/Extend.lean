module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Dense
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Works
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Window
import OAI.NumberTheory.Langlands.BTMetric
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Full windows

Continuous extension from tents. The global Lipschitz estimate
across different bands simplifies comparisons.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.W

open EN

open Analysis.Langlands.Square Filter MeasureTheory Topology

variable {f g : Image} {u v : ℕ → Image}

namespace Approaches

lemma const (h : Frame f) : Approaches f (fun _ => f) :=
  ⟨.of_forall fun _ => tendsto_const_nhds,_,h,fun _ => .rfl⟩

lemma mk_le (h : Approaches f u) (le : ∀ n, v n ≤ᵐ[rays] u n)
    (ae : ∀ᵐ x ∂rays, Tendsto (fun n => v n x) atTop (𝓝 (g x))) : Approaches g v :=
  let ⟨_,b,k⟩ := h.major
  ⟨ae,_,b,fun n => (le n).trans (k n)⟩

lemma peel (h : Approaches f u) (hu : ∀ n, Frame (u n)) {t} (ht : 0 ≤ t) :
    Approaches (peel t f) (fun n => peel t (u n)) :=
  h.mk_le (fun n => (hu n).peel_le ht) (h.ae.mono fun _ a => (a.sub_const t).max tendsto_const_nhds)

lemma slide (h : Approaches f u) (d) : Approaches (slide d f) (fun n => slide d (u n)) :=
  let ⟨_,b,k⟩ := h.major
  ⟨ae_back d h.ae,_,b.slide d,fun n => slide_mono d (k n)⟩

lemma comp (h : Approaches f u) {r} (hr : Tendsto r atTop atTop) :
    Approaches f (u ∘ r) :=
  let ⟨_,b,k⟩ := h.major
  ⟨h.ae.mono fun _ a => a.comp hr,_,b,fun _ => k _⟩

lemma gap (h : Approaches f u) (k : Approaches f v)
    (hu : ∀ n, Frame (u n)) (hv : ∀ n, Frame (v n)) :
    Tendsto (fun n => ∫ x, (u n x - v n x)^2 ∂rays) atTop (𝓝 0) := by
  obtain ⟨a,A,i⟩ := h.major
  obtain ⟨b,B,j⟩ := k.major
  rw [← integral_zero Xi ℝ (μ := rays)]
  refine tendsto_integral_of_dominated_convergence _
    (fun n => ((hu n).integrable_sub_sq (hv n)).aestronglyMeasurable) (A.sup B).integrable_sq ?_ ?_
  · intro n
    filter_upwards [i n,j n,(hu n).nonneg,(hv n).nonneg] with x p q r s
    rw [norm_pow,Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le_iff.mpr ⟨le_max_of_le_left
      ((sub_le_self _ s).trans p), le_max_of_le_right ((sub_le_self _ r).trans q)⟩) _
  filter_upwards [h.ae,k.ae] with x t s
  simpa using (t.sub s).pow 2

end Approaches

variable {p : ℕ} [Fact p.Prime] {B : Bank} [Basis B] {H : Hub B p}
    {A : Node p} {l : ℕ}

lemma approx (hf : Cap A l f) :
    ∃ u, Approaches f u ∧ (∀ n, ProperTent A l (u n)) ∧
      ∀ n, Cap A l (u n ⊔ f) := by
  obtain ⟨_,⟨a,hi⟩,hb⟩ := hf.narrow
  obtain ⟨_,ht,h⟩ := hf.bound
  obtain ⟨u,k,v⟩ := density hf.toFrame ht (purse_nonneg ..) h (hf.energy rfl) (hb.widen hi)
  have n : Narrow A.s.width (Set.Icc a (a+A.s.width)) := ⟨_,.rfl⟩
  have P i : Cap A l (u i) := .of_mask (k i).2.1 n (fun _ => (k i).2.2.2)
  exact ⟨_,v,fun i => ⟨(k i).1,P i⟩,fun i => (P i).sup hf n (k i).2.1.band (hb.widen hi)⟩

namespace Hub
variable (H)

def display (A : Node p) (l : ℕ) (f : Image) :=
  Classical.epsilon fun P : Plate B A l => ∀ u, Approaches f u →
    (∀ n, ProperTent A l (u n)) →
    Tendsto (fun n => H.showTent A l (u n)) atTop (𝓝 P)

variable [EmMetricTheorem]

private lemma gap0 (h : Approaches f u) (k : Approaches f v)
    (hu : ∀ n, ProperTent A l (u n)) (hv : ∀ n, ProperTent A l (v n)) :
    Tendsto (fun n => dist (H.showTent A l (u n)) (H.showTent A l (v n))) atTop (𝓝 0) := by
  have g := h.gap k (fun n => (hu n).cap.toFrame) (fun n => (hv n).cap.toFrame)
  refine squeeze_zero (fun n => dist_nonneg)
    (fun n => Real.le_sqrt_of_sq_le ((H.worksShow _ _).rough (hu n) (hv n))) ?_
  simpa using ((g.const_mul (l:ℝ)).const_mul 2).sqrt

lemma display_limit (h : Approaches f u) (hu : ∀ n, ProperTent A l (u n)) :
    Tendsto (fun n => H.showTent A l (u n)) atTop (𝓝 (H.display A l f)) := by
  have hc : CauchySeq (fun n => H.showTent A l (u n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    by_contra! k
    choose m a n b c using k
    have j := H.gap0 (h.comp (tendsto_atTop_mono a tendsto_id))
      (h.comp (tendsto_atTop_mono b tendsto_id)) (fun _ => hu _) (fun _ => hu _)
    exact (not_le.mpr hε) (ge_of_tendsto j (.of_forall c))
  obtain ⟨b,B,k⟩ := h.major
  obtain ⟨t,ht,T⟩ := B.bound
  obtain ⟨P,-,L⟩ := Em.isComplete_Icc floorQ (Em.c _ _ t) _ hc
    (le_principal_iff.mpr (mem_map.mpr (mem_of_superset univ_mem (fun n _ => ⟨(H.sheet (hu n)).floor,
      (H.worksShow _ _).ceiling (hu n) ht (T.weaken (k n))⟩))))
  have ex : ∃ P, ∀ v, Approaches f v → (∀ n, ProperTent A l (v n)) →
      Tendsto (fun n => H.showTent A l (v n)) atTop (𝓝 P) :=
    ⟨P,fun _ k hv => Tendsto.congr_dist L (H.gap0 h k hu hv)⟩
  exact Classical.epsilon_spec ex u h hu

lemma display_tent (hf : ProperTent A l f) :
    H.display A l f = H.showTent A l f :=
  tendsto_nhds_unique (H.display_limit (.const hf.cap.toFrame) (fun _ => hf)) tendsto_const_nhds

omit [Basis B] [EmMetricTheorem] in
lemma q_limit (h : Approaches f u) (hf : OFit .base A.s f)
    (hu : ∀ n, OFit .base A.s (u n)) (k : ∀ n, OFit .base A.s (u n ⊔ f)) :
    Tendsto (fun n => H.q A (u n)) atTop (𝓝 (H.q A f)) :=
  tends_window (h.gap (.const hf.toFrame) (fun n => (hu n).toFrame)
    (fun _ => hf.toFrame)) _ fun n => (H.glass A).dist_sq (hu n) hf (k n)

lemma profile (hf : Cap A l f) : Sheet H A (scene p f) (H.display A l f) := by
  obtain ⟨u,h,b,c⟩ := approx hf
  have k := H.display_limit h b
  refine ⟨cap_fit hf, ge_of_tendsto k (.of_forall fun n => (H.sheet (b n)).floor),fun i => ?_⟩
  have hc : LipschitzWith 1 (fun P : Plate B A l => front P i) :=
    .of_dist_le_mul fun x y => by simpa using front_dist x y i
  refine tendsto_nhds_unique ((hc.continuous.tendsto _).comp k) ?_
  simp only [Function.comp_def,(H.sheet (b _)).grade]
  exact H.q_limit (h.slide _) (cap_fit hf i) (fun n => cap_fit (b n).cap i)
    (fun n => cap_fit (c n) i)

lemma works (A : Node p) (l) : Works H (Cap A l) (H.display A l) where
  cap := id
  inf hf hg := hf.inf hg.toFrame
  okpeel hf := hf.peel
  sheet := H.profile
  mono := by
    intro f g hf hg le
    obtain ⟨u,h,a,-⟩ := approx hf
    obtain ⟨v,k,b,-⟩ := approx hg
    have e : Approaches f (fun n => u n ⊓ v n) := by
      apply h.mk_le (fun _ => .of_forall fun _ => min_le_left ..)
      filter_upwards [h.ae,k.ae,le] with x i j t
      rw [← min_eq_left t]
      exact i.min j
    have c n := (H.worksShow _ _).inf (a n) (b n)
    exact le_of_tendsto_of_tendsto' (H.display_limit e c) (H.display_limit k b)
      fun n => (H.worksShow _ _).mono (c n) (b n) (.of_forall fun _ => min_le_right ..)
  cool := by
    intro f t hf ht
    obtain ⟨u,h,b,-⟩ := approx hf
    have := BTMetric.topologicalLattice (Plate B A l)
    have hc : Continuous (loosen t : Plate B A l → _) :=
      continuous_const.sup (BTMetric.continuous_shift.comp
        (continuous_id.prodMk continuous_const))
    refine tendsto_nhds_unique (H.display_limit (h.peel (fun n => (b n).cap.toFrame) ht)
      (fun n => (b n).peel ht)) ?_
    simp only [(H.worksShow _ _).cool (b _) ht]
    exact (hc.tendsto _).comp (H.display_limit h b)

lemma limit (hf : Cap A l f) (h : Approaches f u) (k : ∀ n, Cap A l (u n)) :
    Tendsto (fun n => H.display A l (u n)) atTop (𝓝 (H.display A l f)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have g := h.gap (.const hf.toFrame) (fun n => (k n).toFrame) (fun _ => hf.toFrame)
  refine squeeze_zero (fun n => dist_nonneg)
    (fun n => Real.le_sqrt_of_sq_le ((H.works A l).rough (k n) hf)) ?_
  simpa using ((g.const_mul (l:ℝ)).const_mul 2).sqrt

end Hub
end OAI.NumberTheory.Langlands.WeightMonodromy.MT.W
