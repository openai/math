module

public import OAI.NumberTheory.Langlands.LatticeModifications.RaySteam.API
import Mathlib.Tactic.LinearCombination

/-!
# Touch points

A continuous function on finite-dimensional `ℝ^I` has a dense set of local upper quadratic
contact points. At these points, take forward differences along each
axis and a backward difference along the diagonal; their sum is at
most something first-order negligible. We package this as a weaker
criterion `Touch` and give density within the stated box.
-/

open Filter Topology Set

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.RaySteam.Rift

variable {I : Type} [Fintype I]

/-- Forward shift. -/
def step [DecidableEq I] (h : I → ℝ) (i : I) (t : ℝ) (j : I) :=
  if j = i then h j + t else h j

/-- A test for shifts, sufficient for Slit. -/
def Touch [DecidableEq I] (f : (I → ℝ) → ℝ) (h : I → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ t : ℝ, 0 < t ∧
    ∑ i, (f (step h i t) - f h) + (f (fun j => h j - t) - f h) ≤ δ*t

variable [DecidableEq I] {f : (I → ℝ) → ℝ}

private lemma of_quad {h c : I → ℝ} {C : ℝ}
    (max : ∀ᶠ k in 𝓝 h, f k - f h ≤ ∑ j, C * ((k j - c j)^2 - (h j - c j)^2)) :
    Touch f h := by
  intro δ hδ
  have fw : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, f (step h i t) - f h ≤
      C * ((h i + t - c i)^2 - (h i - c i)^2) := by
    refine eventually_all.mpr (fun i => ?_)
    have e : Tendsto (step h i) (𝓝 0) (𝓝 h) := by
      refine tendsto_pi_nhds.mpr (fun j => ?_)
      by_cases eji : j = i
      · simpa [step, eji] using (tendsto_const_nhds (x := h j)).add (tendsto_id (x := 𝓝 (0:ℝ)))
      · simp [step, eji]
    filter_upwards [e.eventually max] with t ht
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (by
      intro j _ ne
      simp [step, ne])] at ht
    simpa only [step, ↓reduceIte] using ht
  have bk : Tendsto (fun t j => h j - t) (𝓝 0) (𝓝 h) := by
    refine tendsto_pi_nhds.mpr (fun j => ?_)
    simpa using (tendsto_const_nhds (x := h j)).sub (tendsto_id (x := 𝓝 (0:ℝ)))
  have sm : ∀ᶠ t : ℝ in 𝓝 0, Fintype.card I * (2*C*t) ≤ δ :=
    (show Continuous (fun t : ℝ => Fintype.card I * (2*C*t)) by fun_prop).continuousAt.eventually
      (ge_mem_nhds (by simpa using hδ))
  refine (Eventually.exists (f := 𝓝[>] (0:ℝ)) ?_)
  filter_upwards [self_mem_nhdsWithin,
    ((fw.and (bk.eventually max)).and sm).filter_mono nhdsWithin_le_nhds] with t ht hts
  obtain ⟨⟨fw,bk⟩,sm⟩ := hts
  refine ⟨ht, (add_le_add (Finset.sum_le_sum (fun i _ => fw i)) bk).trans ?_⟩
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (g := fun _ => 2*C*t*t) (by intros; ring),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right sm (le_of_lt ht)

private lemma exists_touch (cf : Continuous f) {c : I → ℝ} {r : ℝ} (hr : 0 < r) :
    ∃ h ∈ Metric.closedBall c r, Touch f h := by
  have K := isCompact_closedBall c r
  have hc := Metric.mem_closedBall_self (x := c) hr.le
  obtain ⟨m,_,hm⟩ := K.exists_isMaxOn ⟨c,hc⟩ cf.continuousOn
  let C := (f m - f c + 1) / r^2
  have hC : 0 < C := by
    have : 0 ≤ f m - f c := sub_nonneg.mpr (hm hc)
    positivity
  obtain ⟨h,hh,q⟩ := K.exists_isMaxOn ⟨c,hc⟩
    (show Continuous (fun k => f k - ∑ j, C * (k j - c j)^2) by fun_prop).continuousOn
  have near : dist h c < r := by
    refine (dist_pi_lt_iff hr).mpr (fun i => ?_)
    have q0 : f c ≤ f h - ∑ j, C * (h j - c j)^2 := by simpa using q hc
    rw [Real.dist_eq, ← sq_lt_sq₀ (abs_nonneg _) hr.le, sq_abs,
      ← mul_lt_mul_iff_right₀ hC]
    calc
      _ ≤ ∑ j, C * (h j - c j)^2 :=
        Finset.single_le_sum (f := fun j => C * (h j - c j)^2)
          (fun _ _ => by positivity) (Finset.mem_univ i)
      _ < f m - f c + 1 := by linarith [show f h ≤ f m from hm hh]
      _ = C * r^2 := (div_mul_cancel₀ _ (by positivity)).symm
  refine ⟨h, hh, of_quad (C := C) (c := c) ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds_of_mem (Metric.mem_ball.mpr near)] with k hk
  simp only [mul_sub, Finset.sum_sub_distrib]
  have h' := q hk
  simp only [Set.mem_ofPred] at h'
  linear_combination h'

lemma touch (cf : Continuous f) {T : ℝ} (hT : 0 < T) :
    hBox I T ⊆ closure {h | h ∈ hBox I T ∧ Touch f h} := by
  let U : Set (I → ℝ) := univ.pi (fun _ => Ioo 0 T)
  have u : IsOpen U := isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)
  have sub : hBox I T ⊆ closure U := by
    simp only [U, closure_pi_set, closure_Ioo hT.ne]
    exact fun _ h i _ => h i
  refine sub.trans (closure_minimal ?_ isClosed_closure)
  intro c hc
  refine mem_closure_iff_nhds.mpr (fun V hV => ?_)
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hV (u.mem_nhds hc))
  obtain ⟨h,hh,t⟩ := exists_touch (c := c) cf hr
  exact ⟨h, (sub hh).1, fun i => Ioo_subset_Icc_self ((sub hh).2 i trivial), t⟩

end OAI.NumberTheory.Langlands.LatticeModifications.RaySteam.Rift
