module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Plate

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll

open Filter Supply Cube
open scoped Ac

variable {I : Type} {J : I → Type} {U : UFrame I}

/-- Partial section for an ultraproduct of possibly empty fibres. -/
structure Pick (U : UFrame I) (J : I → Type) where
  active : I → Prop
  live : ∀ᶠ i in U.f, active i
  «at» : ∀ {i}, active i → J i

namespace Pick

variable (d : Pick U J)

def map {K : I → Type} (f : ∀ i, J i → K i) : Pick U K :=
  ⟨d.active, d.live, fun {i} h => f i (d.at h)⟩

lemma make {K : I → Type*}
    (ne : ∀ i, Nonempty (K i)) (f : ∀ i, J i → K i) :
    ∃ x : ∀ i, K i, ∀ᶠ i in U.f, ∀ h, x i = f i (d.at h) := by
  apply (U.eventually_exists (P := fun i x => ∀ h, x = f i (d.at h))).mp
  filter_upwards [d.live] with i h
  exact ⟨f i (d.at h), fun _ => rfl⟩

lemma test {P : ∀ i, J i → Prop}
    (h : ∀ d : Pick U J, ∀ᶠ i in U.f, ∀ w, P i (d.at w)) :
    ∀ᶠ i in U.f, ∀ j, P i j := by
  by_contra e
  rw [← Ultrafilter.eventually_not] at e
  simp only [not_forall] at e
  let d : Pick U J := mk _ e fun w => w.choose
  obtain ⟨i,wi,hi⟩ := (d.live.and (h d)).exists
  exact wi.choose_spec (hi wi)

end Pick

open scoped Topology

variable [∀ i, Fintype (J i)]

private lemma cost_bound {α : Type} [Fintype α] {w c : α → ℝ} (hw : ∀ j, 0 ≤ w j)
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ j, |(∑ i, w i) * c j| ≤ ε) :
    |∑ j, w j * c j| ≤ ε := by
  let W := ∑ i, w i
  have nw : 0 ≤ W := Finset.sum_nonneg fun _ _ => hw _
  rcases eq_or_lt_of_le nw with hz | hp
  · have hzj (j) : w j = 0 := by
      refine le_antisymm ?_ (hw j)
      rw [hz]
      exact Finset.single_le_sum (fun i _ => hw i) (Finset.mem_univ _)
    simp [hzj, hε]
  apply le_of_mul_le_mul_left _ hp
  calc
    W * |∑ j, w j * c j| = |∑ j, W * (w j * c j)| := by
      rw [← Finset.mul_sum, abs_mul, abs_of_pos hp]
    _ ≤ ∑ j, |W * (w j * c j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, w j * ε := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [mul_left_comm, abs_mul, abs_of_nonneg (hw _)]
      exact mul_le_mul_of_nonneg_left (h j) (hw _)
    _ = W * ε := (Finset.sum_mul ..).symm

/-- Weighted assay. To show total cost goes to zero
it suffices to produce, for any partial section (year-index selection),
prices along the section validating a certificate; the price times the
mass goes to zero. No choice in empty coordinates.

Certificates may call on extensive construction or hypotheses available
only when the coordinates are occupied, e.g., payment by the *particular*
propeller selected. They ensure that the pricing model computes total cost. -/
theorem assay (w : ∀ i, J i → ℝ) {total : I → ℝ}
    (cert : ∀ i, J i → ℝ → Prop)
    (hw : ∀ i j, 0 ≤ w i j)
    (annual : ∀ᶠ i in U.f, ∀ c : J i → ℝ, (∀ j, cert i j (c j)) → total i = ∑ j, w i j * c j)
    (pick : ∀ d : Pick U J, ∃ c : I → ℝ, (∀ᶠ i in U.f, ∀ h, cert i (d.at h) (c i)) ∧
       Tendsto (fun i => (∑ j, w i j) * c i) U.f (𝓝 0)) :
    Tendsto total U.f (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ok : ∀ᶠ i in U.f, ∀ j, ∃ c, cert i j c ∧ |(∑ j, w i j) * c| ≤ ε / 2 := by
    refine Pick.test fun d => ?_
    obtain ⟨c,hc,tc⟩ := pick d
    filter_upwards [hc, Metric.tendsto_nhds.mp tc _ (half_pos hε)] with i hi ti ha
    refine ⟨_, hi ha, ?_⟩
    simpa [Real.dist_eq] using ti.le

  filter_upwards [annual, ok] with i hi ho
  choose c hc tc using ho
  rw [hi c hc, Real.dist_eq, sub_zero]
  exact lt_of_le_of_lt (cost_bound (hw i) (half_pos hε).le tc) (half_lt_self hε)

lemma mul_small {w c : I → ℝ} (hw : ∃ C, ∀ᶠ i in U.f, |w i| ≤ C)
    (hc : Tendsto c U.f (𝓝 0)) : Tendsto (fun i => w i * c i) U.f (𝓝 0) := by
  obtain ⟨C,hC⟩ := hw
  have t : Tendsto (fun i => C * |c i|) U.f (𝓝 0) := by
    simpa using hc.abs.const_mul C
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hC, t.eventually_lt_const hε] with i hi ht
  rw [Real.dist_eq, sub_zero, abs_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hi (abs_nonneg _)) ht

lemma mul_pos_small {w c : I → ℝ} (hw : ∃ C, ∀ᶠ i in U.f, w i ≤ C)
    (nn : ∀ i, 0 ≤ w i) (hc : Tendsto c U.f (𝓝 0)) :
    Tendsto (fun i => w i * c i) U.f (𝓝 0) := by
  apply mul_small _ hc
  simpa [abs_of_nonneg, nn] using hw

lemma pulled_scale {w c u : I → ℝ} (pos : ∀ i, 0 < u i)
    (h : Tendsto (fun i => (w i * u i) * (c i / u i)) U.f (𝓝 0)) :
    Tendsto (fun i => w i * c i) U.f (𝓝 0) := by
  refine h.congr fun i => ?_
  rw [mul_assoc, mul_div_cancel₀ _ (pos i).ne']

lemma paid {w c u : I → ℝ} (pos : ∀ i, 0 < u i) (nn : ∀ i, 0 ≤ w i)
    (bound : ∃ C, ∀ᶠ i in U.f, w i * u i ≤ C)
    (h : Tendsto (fun i => c i / u i) U.f (𝓝 0)) :
    Tendsto (fun i => w i * c i) U.f (𝓝 0) :=
  pulled_scale pos (mul_pos_small bound (fun i => mul_nonneg (nn i) (pos i).le) h)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll
