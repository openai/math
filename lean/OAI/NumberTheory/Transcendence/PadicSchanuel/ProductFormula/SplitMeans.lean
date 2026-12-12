module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula.SplitLaw

/-!
# Positivity and normalization of the p-adic mean

Bounded functions on the p-adic embeddings are in the domain of the selected
mean. Their positivity and normalization give the corresponding properties of
the associated mass.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula

open OAI.NumberTheory.Transcendence.Schanuel.Places

variable {p : ℕ} [Fact p.Prime]

lemma PadicLogBounded.const (c : ℝ) : PadicLogBounded (fun _ : PadicAlgEquiv p => c) := by
  have hp : 0 < Real.log p := Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have h := (LogBoundedOn.log (π := padicPlace (p := p)) p).const_mul (c / -Real.log p)
  simpa only [padicPlace_log_p, div_mul_cancel₀ _ (neg_ne_zero.mpr hp.ne')] using h

lemma PadicLogBounded.bdd {f : PadicAlgEquiv p → ℝ} (c : ℝ) (h : ∀ σ, |f σ| ≤ c) : PadicLogBounded f :=
  (PadicLogBounded.const c).mono_abs h

namespace Law

variable (μ : ProductFormula.Law p)

@[simp] lemma paid_const (c : ℝ) : μ.paid (fun _ => c) = c := by
  simpa only [μ.paid_one, mul_one] using mean_const_mul μ.paid c (fun _ => 1)

lemma arch_mono {f g} (hf : ArchLogBounded f) (hg : ArchLogBounded g) (h : ∀ σ, f σ ≤ g σ) :
    μ.arch f ≤ μ.arch g :=
  μ.toLaw.arch_mono hf hg h

lemma paid_mono {f g} (hf : PadicLogBounded f) (hg : PadicLogBounded g) (h : ∀ σ, f σ ≤ g σ) :
    μ.paid f ≤ μ.paid g := by
  rw [← sub_nonneg, ← mean_sub]
  exact μ.paid_nonneg (hg.sub hf) (fun σ => sub_nonneg.mpr (h σ))

lemma unpaid_mono {f g} (hf : AwayLogBounded f) (hg : AwayLogBounded g) (h : ∀ v, f v ≤ g v) :
    μ.unpaid f ≤ μ.unpaid g := by
  rw [← sub_nonneg, ← mean_sub]
  exact μ.unpaid_nonneg (hg.sub hf) (fun v => sub_nonneg.mpr (h v))

lemma mass_nonneg (s : Set (PadicAlgEquiv p)) : 0 ≤ μ.mass s :=
  μ.paid_nonneg ((PadicLogBounded.const _).indicator s)
    (fun σ => by by_cases h : σ ∈ s <;> simp [h])

lemma mass_mono {s t : Set (PadicAlgEquiv p)} (hst : s ⊆ t) : μ.mass s ≤ μ.mass t := by
  refine μ.paid_mono ((PadicLogBounded.const _).indicator s) ((PadicLogBounded.const _).indicator t) fun σ => ?_
  by_cases h : σ ∈ s
  · simp [h, hst h]
  · by_cases ht : σ ∈ t <;> simp [h, ht]

@[simp] lemma mass_univ : μ.mass Set.univ = 1 := by simp [mass]

lemma mass_le_one (s : Set (PadicAlgEquiv p)) : μ.mass s ≤ 1 :=
  (μ.mass_mono (Set.subset_univ _)).trans μ.mass_univ.le

end Law
end OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula
