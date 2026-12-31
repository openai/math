module

public import OAI.NumberTheory.Langlands.MeanLimit
public import OAI.NumberTheory.Langlands.UFrame.Saturation

/-!
# Bounded convergence for ultralimits of means

Means need not have bounded convergence. But for an ultralimit mean
(countably incomplete ultrafilter), we do have bounded convergence
on observables in the ultraproduct. In lieu of building Loeb measure,
we use saturation and an elementary positive-density lemma.
-/

public section

namespace OAI.NumberTheory.Langlands.Mean

open Filter Set Topology

section Density

variable {α : Type*} (μ : Mean α) (B : ℕ → Set α)

private lemma density_step (A : Set α)
    (h : ¬ Tendsto (fun n => μ.mass (A ∩ B n)) atTop (𝓝 0)) (k : ℕ) :
    ∃ n ≥ k, ¬ Tendsto (fun m => μ.mass (A ∩ B n ∩ B m)) atTop (𝓝 0) := by
  by_contra! hn
  simp only [Metric.tendsto_nhds, not_forall, not_eventually, not_lt,
    Real.dist_eq, sub_zero, abs_of_nonneg (μ.mass_nonneg _)] at h
  obtain ⟨ε,hε,h⟩ := h
  obtain ⟨n, hn'⟩ := exists_nat_gt (1 / (ε/2))
  suffices ∀ m : ℕ, ∃ C, m * (ε/2) ≤ μ.mass C ∧
      Tendsto (fun i => μ.mass (C ∩ B i)) atTop (𝓝 0) by
    obtain ⟨C,hC,_⟩ := this n
    exact (not_lt_of_ge (hC.trans (μ.mass_le_one C))) ((div_lt_iff₀ (half_pos hε)).mp hn')
  intro m
  induction m with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨C,hC,limC⟩ := ih
    obtain ⟨i,hi,hik,hCi⟩ := (h.and_eventually ((eventually_ge_atTop k).and
      (limC.eventually (gt_mem_nhds (half_pos hε))))).exists
    refine ⟨C ∪ (A ∩ B i), ?_, ?_⟩
    · have le : μ.mass (C ∩ (A ∩ B i)) ≤ ε/2 :=
        (μ.mass_mono (inter_subset_inter_right C inter_subset_right)).trans hCi.le
      push_cast
      linarith [μ.mass_union_add_mass_inter C (A ∩ B i)]
    · have lim := limC.add (hn i hik)
      rw [add_zero] at lim
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _ => μ.mass_nonneg _)
      intro j
      simp only [union_inter_distrib_right]
      exact μ.mass_union_le ..

lemma density (h : ¬ Tendsto (fun n => μ.mass (B n)) atTop (𝓝 0)) :
    ∃ f : ℕ → ℕ, (∀ k, k ≤ f k) ∧
      ∀ n, 0 < μ.mass {a | ∀ k < n, a ∈ B (f k)} := by
  let X := {A : Set α // ¬ Tendsto (fun n => μ.mass (A ∩ B n)) atTop (𝓝 0)}
  choose g hg hg' using fun (x : X) k => μ.density_step B _ x.property k
  let x : ℕ → X := Nat.rec ⟨univ, by simp [h]⟩ (fun k y => ⟨_, hg' y k⟩)
  have step k : (x (k+1)).val = (x k).val ∩ B (g (x k) k) := rfl
  have mono : Antitone (fun k => (x k).val) := antitone_nat_of_succ_le
    (fun k => by simpa only [step] using inter_subset_left)
  refine ⟨fun k => g (x k) k, fun k => hg (x k) k, fun n => ?_⟩
  by_contra! le
  apply (x n).property
  refine tendsto_const_nhds.congr (fun i => le_antisymm (μ.mass_nonneg _)
    ((μ.mass_mono ?_).trans le))
  intro a ha k hk
  have hr : a ∈ (x (k+1)).val := mono (Nat.succ_le_of_lt hk) ha.1
  rw [step] at hr
  exact hr.2

end Density

variable {α I : Type*} (u : UFrame I) [u.CI] {X : I → Type*}

lemma mass_saturated (m : ∀ i, Mean (X i)) (p : ∀ i, X i → α)
    (B : ℕ → Set α) (h : ∀ x : ∀ i, X i, ∀ᶠ n in atTop, ∀ᶠ i in u.f, p i (x i) ∉ B n) :
    Tendsto (fun n => (lim u.ultra (fun i => (m i).map (p i))).mass (B n)) atTop (𝓝 0) := by
  by_contra bad
  obtain ⟨f,hf,pos⟩ := density _ _ bad
  have : ∀ i, Nonempty (X i) := fun i => (m i).nonempty
  obtain ⟨x,hx⟩ := u.saturation_nat (P := fun i k x => p i x ∈ B (f k))
    (fun n => by
      filter_upwards [(tendsto_mass_lim ..).eventually (lt_mem_nhds (pos n))] with i hi
      by_contra ne
      have empty : p i ⁻¹' {a | ∀ k < n, a ∈ B (f k)} = ∅ := not_nonempty_iff_eq_empty.mp ne
      simp [mass_map, empty] at hi)
  have limf : Tendsto f atTop atTop := tendsto_atTop_mono hf tendsto_id
  obtain ⟨k,hk⟩ := (limf.eventually (h x)).exists
  obtain ⟨i,hi,hix⟩ := (hk.and (hx k)).exists
  exact hi hix

/-- Bounded convergence for an ultralimit mean, assuming convergence
to zero on all sections. -/
lemma tendsto_saturated (m : ∀ i, Mean (X i)) (p : ∀ i, X i → α)
    {f : ℕ → α → ℝ} {C : ℝ} (bd : ∀ n x, |f n x| ≤ C)
    (h : ∀ x : ∀ i, X i, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ᶠ i in u.f, |f n (p i (x i))| < ε) :
    Tendsto (fun n => lim u.ultra (fun i => (m i).map (p i)) (f n)) atTop (𝓝 0) := by
  let μ := lim u.ultra (fun i => (m i).map (p i))
  rw [Metric.tendsto_nhds]
  intro ε hε
  let B n := {a | ¬ |f n a| < ε/2}
  have L := (mass_saturated u m p B (by
    intro x
    simpa only [B, mem_ofPred_eq, not_not] using h x _ (half_pos hε))).const_mul C
  rw [mul_zero] at L
  filter_upwards [L.eventually (gt_mem_nhds (half_pos hε))] with n hn
  have hb := HasBound.of_abs_le (bd n)
  rw [Real.dist_eq, sub_zero]
  apply (μ.abs_le_mean_abs hb).trans_lt
  apply (μ.le_mass (s := B n) hb.abs (fun x _ => bd n x)
    (fun x hx => (not_not.mp hx).le)).trans_lt
  change C * μ.mass (B n) < ε/2 at hn
  linarith [mul_nonneg hε.le (μ.mass_nonneg (B n))]

end OAI.NumberTheory.Langlands.Mean
