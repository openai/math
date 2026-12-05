module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic.Linarith

namespace OAI

/-!
# Mass accounting for compactness

An abstract lemma for tracking charges when two energy densities
converge away from a null set and one is uniformly bounded.
-/

noncomputable section
open Filter Set MeasureTheory Topology

namespace Yamabe.Continuation.PerturbedEquations.Compactness

@[expose] public section

/-- Real charge vector and two energy densities for each component. -/
structure EnergyProfile (X : Type) [MeasurableSpace X] (N : Type) where
  vol   : Measure X
  plus  : N → X → ℝ
  minus : N → X → ℝ
  k     : N → ℝ

end

namespace EnergyProfile
variable {X : Type} [MeasurableSpace X] {N : Type}

@[expose] public section

/-- Shifted difference density; if `plus ≤ C` this dominates `minus`. -/
def density (p : EnergyProfile X N) (C : ℝ) (n : N) (x : X) : ℝ :=
  C - (p.plus n x - p.minus n x)

/-- Total minus mass in a region. -/
def energy [Fintype N] (p : EnergyProfile X N) (s : Set X) : ℝ :=
  ∫ x in s, ∑ n, p.minus n x ∂p.vol

/-- Quantized profile. `A` is a (positive) normalizing constant. -/
structure Quantized (p : EnergyProfile X N) (A : ℝ) : Prop where
  finite : IsFiniteMeasure p.vol
  plus_int (n : N) : Integrable (p.plus n) p.vol
  minus_int (n : N) : Integrable (p.minus n) p.vol
  nonneg (n : N) (x : X) : 0 ≤ p.minus n x
  quantization (n : N) : -A * p.k n = (∫ x, p.plus n x ∂p.vol) - ∫ x, p.minus n x ∂p.vol
  integral_charge (n : N) : ∃ m : ℤ, p.k n = m

end

variable {p : EnergyProfile X N} {A C : ℝ}

lemma minus_le_den (hp : ∀ n x, p.plus n x ≤ C) (n : N) (x : X) :
    p.minus n x ≤ p.density C n x := by
  unfold density
  linarith only [hp n x]

lemma Quantized.den_int (hp : p.Quantized A) (C : ℝ) (n : N) : Integrable (p.density C n) p.vol :=
  letI := hp.finite
  (integrable_const _).sub ((hp.plus_int n).sub (hp.minus_int n))

lemma Quantized.integral_den (hp : p.Quantized A) (C : ℝ) (n : N) :
    (∫ x, p.density C n x ∂p.vol) = p.vol.real univ * C + A * p.k n := by
  let := hp.finite
  have h : Integrable (fun x => p.plus n x - p.minus n x) p.vol :=
    (hp.plus_int n).sub (hp.minus_int n)
  unfold density
  rw [integral_sub (integrable_const _) h, integral_sub (hp.plus_int n) (hp.minus_int n),
    ← hp.quantization, neg_mul, sub_neg_eq_add, integral_const, smul_eq_mul]

/-- Conservation identity written on an open set via its complement. -/
lemma Quantized.balance (hp : p.Quantized A) (C : ℝ) (n : N) {U : Set X} (hU : MeasurableSet U) :
    (∫ x in U, p.density C n x ∂p.vol) - A * p.k n =
      p.vol.real univ * C - ∫ x in Uᶜ, p.density C n x ∂p.vol := by
  have h := integral_add_compl hU (hp.den_int C n)
  rw [hp.integral_den] at h
  exact sub_eq_sub_iff_add_eq_add.mpr h

lemma Quantized.energy_le [Fintype N] (hp : p.Quantized A)
    (hA : 0 < A) (hbound : ∀ n x, p.plus n x ≤ C) (hk : ∀ n, p.k n ≤ 0) :
    p.energy univ ≤ Fintype.card N * (p.vol.real univ * C) := by
  rw [energy, Measure.restrict_univ]
  rw [integral_finsetSum _ (fun n _ => hp.minus_int n)]
  calc
    _ ≤ ∑ _ : N, p.vol.real univ * C := Finset.sum_le_sum fun n _ ↦ by
      apply le_trans (integral_mono (hp.minus_int n) (hp.den_int C n) (minus_le_den hbound n))
      rw [hp.integral_den]
      exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hA.le (hk n))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma Quantized.energy_mono [Fintype N] (hp : p.Quantized A) :
    Monotone p.energy := by
  intro s t h
  unfold energy
  exact setIntegral_mono_set
    (integrable_finsetSum _ (fun n _ ↦ hp.minus_int n)).integrableOn
    (.of_forall fun x ↦ Finset.sum_nonneg fun n _ ↦ hp.nonneg n x)
    (.of_forall fun _ hx ↦ h hx)

variable {I : Type} {l : Filter I} {ps : I → EnergyProfile X N}

/-- Uniform mass bound from the uniform plus bound and nonpositive charges,
assuming convergence of total volumes. -/
public theorem energy_bdd [Fintype N] (hA : 0 < A)
    (hps : ∀ᶠ i in l, (ps i).Quantized A)
    (hbound : ∀ᶠ i in l, ∀ n x, (ps i).plus n x ≤ C)
    (hk : ∀ᶠ i in l, ∀ n, (ps i).k n ≤ 0)
    {v : ℝ} (hv : Tendsto (fun i ↦ (ps i).vol.real univ) l (𝓝 v)) :
    ∃ M : ℝ, ∀ᶠ i in l, ∀ s, (ps i).energy s ≤ M := by
  obtain ⟨M, hM⟩ := ((hv.mul_const C).const_mul (Fintype.card N : ℝ)).isBoundedUnder_le
  change ∀ᶠ i in l, (Fintype.card N : ℝ) * ((ps i).vol.real univ * C) ≤ M at hM
  use M
  filter_upwards [hps, hbound, hk, hM] with i hi hb hki hMi
  exact fun s => (hi.energy_mono (subset_univ s)).trans ((hi.energy_le hA hb hki).trans hMi)

variable [Fintype N] [TopologicalSpace X]

lemma small_open {vol : Measure X} [vol.OuterRegular] {D : Set X} (hD : vol D = 0)
    (f : N → X → ℝ) (hf : ∀ n, Integrable (f n) vol) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U ⊇ D, IsOpen U ∧ ∀ n, (∫ x in U, f n x ∂vol) < δ := by
  have h : ∀ᶠ U in comap vol (𝓝 0), ∀ n, (∫ x in U, f n x ∂vol) < δ :=
    eventually_all.mpr fun n ↦ ((hf n).tendsto_setIntegral_nhds_zero (s := id)
      tendsto_comap).eventually (gt_mem_nhds hδ)
  obtain ⟨s, hs, h⟩ := h
  obtain ⟨ε, hε, hεs⟩ := ENNReal.nhds_zero_basis.mem_iff.mp hs
  obtain ⟨U, hDU, hU, hμ⟩ := D.exists_isOpen_lt_of_lt ε (hD.trans_lt hε)
  exact ⟨U, hDU, hU, h (hεs hμ)⟩

variable [CompactSpace X] [OpensMeasurableSpace X] {D : Set X}
variable (hps : ∀ᶠ i in l, (ps i).Quantized A) (hp : p.Quantized A) (hD : p.vol D = 0)
  (hor : p.vol.OuterRegular)
  (hbound : ∀ᶠ i in l, ∀ n x, (ps i).plus n x ≤ C)
  (hv : Tendsto (fun i ↦ (ps i).vol.real univ) l (𝓝 (p.vol.real univ)))
  (hconv : ∀ (K : Set X), IsCompact K → K ⊆ Dᶜ → ∀ n,
    Tendsto (fun i ↦ ∫ x in K, (ps i).density C n x ∂(ps i).vol) l
      (𝓝 (∫ x in K, p.density C n x ∂p.vol)))
include hps hp hD hor hbound hv hconv

lemma near_mass_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ U ⊇ D, IsOpen U ∧ ∀ᶠ i in l, ∀ n,
      (∫ x in U, (ps i).minus n x ∂(ps i).vol) - A * (ps i).k n < δ - A * p.k n := by
  obtain ⟨U, hDU, hU, hu⟩ := small_open hD _ (hp.den_int C) hδ
  refine ⟨U, hDU, hU, eventually_all.mpr fun n ↦ ?_⟩
  have h := (hv.mul_const C).sub
    (hconv Uᶜ hU.isClosed_compl.isCompact (compl_subset_compl.mpr hDU) n)
  rw [← hp.balance C n hU.measurableSet] at h
  have hev := h.eventually (gt_mem_nhds (sub_lt_sub_right (hu n) (A * p.k n)))
  filter_upwards [hev, hps, hbound] with i hlt hi hb
  rw [← hi.balance C n hU.measurableSet] at hlt
  apply lt_of_le_of_lt _ hlt
  exact sub_le_sub_right
    (integral_mono (hi.minus_int n).integrableOn (hi.den_int C n).integrableOn
      (minus_le_den hb n)) _

/-- Charge upper bound in the limit, and no minus concentration in case
of equality. It suffices to have convergence of the shifted difference
masses on compact sets away from the volume-null set `D`. -/
public theorem charge_limit [LocallyCompactSpace X] (hA : 0 < A) {ε : ℝ} (hε : 0 < ε)
    (hconc : ∀ x ∈ D, ∀ K, IsCompact K → K ∈ 𝓝 x → ∀ᶠ i in l, ε ≤ (ps i).energy K) :
    (∀ᶠ i in l, p.k ≤ (ps i).k) ∧
    ((∃ᶠ i in l, (ps i).k = p.k) → D = ∅) := by
  constructor
  · obtain ⟨U, _, _, hu⟩ := near_mass_lt hps hp hD hor hbound hv hconv hA
    filter_upwards [hu, hps] with i hi hgood
    intro n
    have h0 : 0 ≤ ∫ x in U, (ps i).minus n x ∂(ps i).vol := integral_nonneg (hgood.nonneg n)
    have h : p.k n < (ps i).k n + 1 := (mul_lt_mul_iff_right₀ hA).mp (by
      linarith only [hi n, h0])
    obtain ⟨m, hm⟩ := hp.integral_charge n
    obtain ⟨m', hm'⟩ := hgood.integral_charge n
    rw [hm, hm'] at h ⊢
    exact Int.cast_le.mpr (Int.lt_add_one_iff.mp (by exact_mod_cast h))
  · intro heq
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    let δ : ℝ := ε / (Fintype.card N + 1)
    have hc : (0:ℝ) < Fintype.card N + 1 :=
      add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
    have hδ : 0 < δ := div_pos hε hc
    obtain ⟨U, hDU, hU, hu⟩ := near_mass_lt hps hp hD hor hbound hv hconv hδ
    obtain ⟨K, hK, hxK, hKU⟩ := exists_compact_subset hU (hDU hx)
    rw [mem_interior_iff_mem_nhds] at hxK
    obtain ⟨i, he, hi, hgood, hlow⟩ :=
      (heq.and_eventually (hu.and (hps.and (hconc x hx K hK hxK)))).exists
    rw [he] at hi
    apply (hlow.trans (hgood.energy_mono hKU)).not_gt
    unfold energy
    rw [integral_finsetSum _ (fun n _ ↦ (hgood.minus_int n).integrableOn)]
    calc
      _ ≤ ∑ _ : N, δ :=
        Finset.sum_le_sum fun n _ ↦ ((sub_lt_sub_iff_right _).mp (hi n)).le
      _ = Fintype.card N * δ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ < (Fintype.card N + 1) * δ := mul_lt_mul_of_pos_right (lt_add_one _) hδ
      _ = ε := mul_div_cancel₀ ε hc.ne'

end EnergyProfile
end Yamabe.Continuation.PerturbedEquations.Compactness

end

end OAI
