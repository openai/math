module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Prediction.Transfer
public import OAI.NumberTheory.ShaFiniteness.Thermal.Purity.Draw
public import OAI.NumberTheory.ShaFiniteness.Thermal.Purity.Local

/-!
## Isolating an inexpensive, diffuse, homogeneous window

Charge both guessing and prediction expense. They must be small
throughout the isolated interval (fresh index chosen *after*
isolation). Thus posterior has no heavy atom. By local homogeneity
we can measure prediction error using this posterior and the *root*
rank.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Thermal

open Filter
open scoped Topology

lemma Draw.isolate_fresh {L : Type*} [Lattice L] [BoundedOrder L] {ι : Type*} [Fintype ι]
    (d : Draw L ι) (total : d.mass ⊤ = 1)
    (cost : ℕ → Seg L → ℝ) (b : ∀ n, Budget (cost n)) (cheap : ∀ n, cost n ⊤ ≤ 1)
    {fresh : ℕ → Seg L → Prop} (f : ∀ I, ∀ᶠ n in atTop, fresh n I)
    {e : ℝ} (pos : 0 < e) (small : e ≤ 1) :
    ∃ I n, 0 < d.mass I ∧ fresh n I ∧ cost n I ≤ 4 * d.mass I ∧
      ∀ J ≤ I, ∀ i, d.post I i * d.mass J ≤ d.color i J + e * d.mass I := by
  have lim I : ∃ c, Tendsto (fun n => cost n I) (Ultrafilter.of (atTop : Filter ℕ)) (𝓝 c) :=
    converges_bounded (.of_forall fun n =>
      ⟨(b n).nn _, ((b n).mono le_top).trans (cheap n)⟩)
  choose c tend using lim
  have bc : Budget c := by
    constructor
    · exact fun I => ge_of_tendsto' (tend I) (fun n => (b n).nn _)
    · intro I x h
      exact le_of_tendsto_of_tendsto' ((tend _).add (tend _)) (tend I) fun n => (b n).split I h
  obtain ⟨I,m,h,t⟩ := d.isolate bc (le_of_tendsto' (tend _) cheap) total pos small
  have h' : c I < 4 * d.mass I := by linarith
  obtain ⟨n,hc,hf⟩ := (((tend I).eventually (ge_mem_nhds h')).and
    ((f I).filter_mono (Ultrafilter.of_le atTop))).exists
  exact ⟨I,n,m,hf,hc,t⟩

namespace Frame
open OAI.NumberTheory.HeckeWeil.AR Real Filter MeasureTheory
open scoped Topology BigOperators

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L}
  (r : Frame D) (n : ℕ)

def mistakes (I) :=
  𝔼 i, localErr (r.ν (some i)) (r.predictor n) (r.signal n i) I

lemma mistakes_budget : Budget (r.mistakes n) where
  nn _ := avg_nn fun _ => localErr_nn ..
  split I _ h := by
    rw [mistakes, mistakes, mistakes, ← Finset.expect_add_distrib]
    exact avg_le fun _ => (localErr_budget ..).split I h

variable [Nonempty ι]

lemma mistakes_top : r.mistakes n ⊤ ≤ 1/p.P^30 := by
  simp only [mistakes, localErr_top]
  exact r.prediction n

/-- Combined cost with guessing resource g. -/
def cost (g : Seg r.Tan → ℝ) (I) := 10 * g I + p.P^20 * r.mistakes n I

omit [Nonempty ι] in
lemma cost_budget {g} (h : Budget g) : Budget (r.cost n g) := by
  have := p.P_pos
  constructor
  · exact fun I => add_nonneg (mul_nonneg (by norm_num) (h.nn _))
      (mul_nonneg (by positivity) ((r.mistakes_budget n).nn _))
  · intro I x hx
    unfold cost
    linear_combination 10 * h.split I hx + p.P^20 * (r.mistakes_budget n).split I hx

lemma cost_top {g} (cheap : g ⊤ ≤ 5 * δ p) : r.cost n g ⊤ ≤ 1 := by
  refine (add_le_add (mul_le_mul_of_nonneg_left cheap (by norm_num))
    (mul_le_mul_of_nonneg_left (r.mistakes_top n) (pow_pos p.P_pos _).le)).trans ?_
  money

def draw : Draw r.Tan ι where
  color i I := I.d (r.ν (some i)) / N ι
  nn i I := div_nonneg (I.d_nonneg (r.ν _).mono) (N_pos ι).le
  split i I _ h := by rw [← add_div, I.d_split]

lemma mass (I) : r.draw.mass I = I.d (r.ν none) := by
  change (∑ i, I.d (r.ν (some i)) / N ι) = _
  rw [← Finset.sum_div, ← N_mul_avg, d_avg, mul_div_cancel_left₀ _ (N_pos ι).ne']


lemma draw_total : r.draw.mass ⊤ = 1 := by
  simp [mass, Seg.d, Seg.top_fst, Seg.top_snd]

def err (I) (i) :=
  localErr (r.ν none) (r.predictor n) (r.signal n i) I

lemma transfer_error {I} {t}
    (h : ∀ J ≤ I, ∀ i, r.draw.post I i * r.draw.mass J ≤ r.draw.color i J + t) :
    (∑ i, r.draw.post I i * r.err n I i) ≤ r.mistakes n I + N ι * (4*M p * t) := by
  simp only [r.mass] at h
  refine (Finset.sum_le_sum fun i _ => localErr_change (r.ν none) I
    (r.model_box n (steps p)) (r.signal_box n i) (r.ν (some i)) (fun J s => h J s i)).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← N_mul_avg,
    mul_div_cancel_left₀ _ (N_pos ι).ne', ← N_mul_avg, Fintype.expect_const]
  rfl

theorem window : ∃ I n, 0 < r.draw.mass I ∧ r.Early n I ∧
    (∀ i, r.draw.post I i ≤ 1/2) ∧
    (∑ i, r.draw.post I i * r.err n I i) ≤ 1/p.P^19 * r.draw.mass I := by
  have hp := p.P_pos
  have hn : 1 ≤ N ι := by unfold N; exact_mod_cast Fintype.card_pos
  have := N_pos ι
  have eplus : 0 < δ p / N ι := div_pos (δ_pos p) this
  obtain ⟨g,b,q,guess⟩ := r.guess r.aux_small
  obtain ⟨I,n,m,f,c,t⟩ := r.draw.isolate_fresh r.draw_total _
    (fun n => r.cost_budget n b) (fun n => r.cost_top n q)
    r.eventually_early eplus (by money)
  unfold cost at c
  refine ⟨I,n,m,f,?_,?_⟩
  · intro i
    rw [Draw.post, div_le_iff₀ m]
    refine (guess I i).trans ?_
    linarith [mul_nonneg (pow_pos hp 20).le ((r.mistakes_budget n).nn I)]
  · apply (r.transfer_error n t).trans
    have e : r.mistakes n I ≤ 4/p.P^20 * r.draw.mass I := by
      rw [div_mul_eq_mul_div, le_div_iff₀' (pow_pos hp _)]
      linarith [b.nn I]
    apply (add_le_add_left e _).trans
    rw [← mul_assoc (4 * M p), ← mul_assoc (N ι), ← add_mul, mul_left_comm (N ι),
      mul_div_cancel₀ _ (N_pos ι).ne']
    exact mul_le_mul_of_nonneg_right (by money) m.le

end Frame
end OAI.NumberTheory.ShaFiniteness.Thermal
