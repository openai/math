module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Tune

/-! Real asymptotic inequalities in the arena. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer

open Filter
open scoped Topology

variable {I : Type*} {U : UFrame I} {f g h k : I → ℝ} {a b : ℝ}

theorem Fits.of_eventually (hfg : f ≤ᶠ[U.f] g) : Fits U f g :=
  fun _ he ↦ hfg.mono (fun _ hi ↦ hi.trans (le_add_of_nonneg_right he.le))

theorem Fits.refl (U : UFrame I) (f : I → ℝ) : Fits U f f :=
  .of_eventually (Eventually.of_forall (fun _ ↦ le_rfl))

theorem Fits.trans (fg : Fits U f g) (gh : Fits U g h) : Fits U f h := by
  intro ε he
  filter_upwards [fg _ (half_pos he), gh _ (half_pos he)] with i h₁ h₂
  linarith

theorem Fits.add (fg : Fits U f g) (hk : Fits U h k) :
    Fits U (fun i ↦ f i + h i) (fun i ↦ g i + k i) := by
  intro ε he
  filter_upwards [fg _ (half_pos he), hk _ (half_pos he)] with i h₁ h₂
  linarith

theorem Fits.sum {α : Type*} (s : Finset α) {f g : α → I → ℝ}
    (hl : ∀ x ∈ s, Fits U (f x) (g x)) :
    Fits U (fun i ↦ ∑ x ∈ s, f x i) (fun i ↦ ∑ x ∈ s, g x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Fits.refl U (fun _ ↦ 0)
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact (hl x (Finset.mem_insert_self ..)).add
      (ih (fun _ hy ↦ hl _ (Finset.mem_insert_of_mem hy)))

theorem Fits.le (fg : Fits U f g)
    (hf : Tendsto f U.f (𝓝 a)) (hg : Tendsto g U.f (𝓝 b)) : a ≤ b :=
  le_of_forall_pos_le_add (fun _ he ↦
    le_of_tendsto_of_tendsto hf (hg.add_const _) (fg _ he))

theorem Fits.of_le (hf : Tendsto f U.f (𝓝 a)) (hg : Tendsto g U.f (𝓝 b))
    (h : a ≤ b) : Fits U f g :=
  fun _ he ↦ (hf.eventually_lt (hg.add_const _) (h.trans_lt (lt_add_of_pos_right _ he))).mono
    (fun _ hi ↦ hi.le)

theorem Fits.squeeze_zero (fg : Fits U f 0)
    (h : ∀ᶠ i in U.f, 0 ≤ f i) : Tendsto f U.f (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [fg _ (half_pos he), h] with i hi hn
  have : f i ≤ ε/2 := by simpa using hi
  simpa [abs_of_nonneg hn] using this.trans_lt (half_lt_self he)

theorem Fits.mono {f' g' : I → ℝ} (fg : Fits U f g) (hf : f' ≤ f) (hg : g ≤ g') :
    Fits U f' g' :=
  (Fits.of_eventually (Eventually.of_forall hf)).trans
    (fg.trans (Fits.of_eventually (Eventually.of_forall hg)))

theorem Fits.const_mul (c : ℝ) (hc : 0 ≤ c) (fg : Fits U f g) :
    Fits U (fun i ↦ c * f i) (fun i ↦ c * g i) := by
  obtain rfl|h := hc.eq_or_lt
  · simpa only [zero_mul] using Fits.refl U (fun _ ↦ (0:ℝ))
  intro ε he
  filter_upwards [fg _ (div_pos he h)] with i hi
  simpa [mul_add, mul_div_cancel₀ _ h.ne'] using mul_le_mul_of_nonneg_left hi hc

theorem Fits.limit_const {α : Type*} {l : Filter α} [l.NeBot] {c : α → ℝ}
    (hc : Tendsto c l (𝓝 0))
    (hh : ∀ᶠ x in l, Fits U f (fun i ↦ g i + c x)) :
    Fits U f g := by
  intro ε he
  obtain ⟨x,hx,hc'⟩ := (hh.and (hc.eventually (gt_mem_nhds (half_pos he)))).exists
  change c x < ε/2 at hc'
  filter_upwards [hx _ (half_pos he)] with i hi
  linarith

end OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer
