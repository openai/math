module

public import OAI.NumberTheory.Langlands.StepFunctions
public import OAI.NumberTheory.Langlands.Digit.Period
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Index of the first turn after a log clock

`after p r u` is the least `k` for which `r < u + k * logP p`, matching
the left-open convention on clocks. Also the offset convention used by
`Digit.unfoldFrom` (`-toIocDiv`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Digit Set MeasureTheory

variable (p : ℕ) [Fact p.Prime]

def after (r u : ℝ) : ℤ := -toIocDiv (logP_pos p) r u

variable {r s u : ℝ} {k : ℤ}

lemma after_eq :
    after p r u = k ↔ u + k * logP p ∈ Ioc r (r + logP p) := by
  rw [after, neg_eq_iff_eq_neg, toIocDiv_eq_iff, neg_smul, sub_neg_eq_add, zsmul_eq_mul]

lemma after_lt (r u : ℝ) :
    r < u + after p r u * logP p :=
  ((after_eq p).mp rfl).1

lemma after_upper (r u : ℝ) :
    u + after p r u * logP p ≤ r + logP p :=
  ((after_eq p).mp rfl).2

lemma after_le :
    after p r u ≤ k ↔ r < u + k * logP p := by
  constructor
  · intro h
    exact (after_lt ..).trans_le (by gcongr)
  · intro h
    have h' : (after p r u : ℝ) < k + 1 :=
      lt_of_mul_lt_mul_right (by linarith [after_upper p r u]) (logP_pos p).le
    have : after p r u < k + 1 := by exact_mod_cast h'
    omega

lemma lt_after :
    k < after p r u ↔ u + k * logP p ≤ r := by
  rw [← not_le, after_le, not_lt]

lemma after_mono (h : r ≤ s) : after p r u ≤ after p s u :=
  (after_le p).mpr (h.trans_lt (after_lt ..))

lemma after_move (r u j : ℝ) :
    after p r (u+j) = after p (r-j) u := by
  rw [after_eq, mem_Ioc]
  constructor
  · linarith [after_lt p (r-j) u]
  · linarith [after_upper p (r-j) u]

lemma after_turn (r u : ℝ) (k : ℤ) :
    after p (r + k * logP p) u = after p r u + k := by
  rw [after_eq, Int.cast_add]
  constructor
  · linarith [after_lt p r u]
  · linarith [after_upper p r u]

lemma after_turn' (r u : ℝ) (k : ℤ) :
    after p r (u + k * logP p) = after p r u - k := by
  rw [after_move, sub_eq_add_neg, ← neg_mul, ← Int.cast_neg, after_turn]
  rfl

private def cut (r : ℝ) := r - after p r 0 * logP p

private lemma cut_mem (r : ℝ) : cut p r ∈ Ico (-logP p) 0 := by
  unfold cut
  constructor
  · linarith [after_upper p r 0]
  · linarith [after_lt p r 0]

private lemma on_slit (r : ℝ) (hu : u ∈ slit p) :
    after p r u = after p r 0 + if u ≤ cut p r then 1 else 0 := by
  unfold cut
  rw [after_eq, mem_Ioc]
  split
  · push_cast
    constructor <;> linarith [after_lt p r 0,hu.1]
  · rw [add_zero]
    constructor <;> linarith [after_upper p r 0,hu.2]

lemma step_after (r : ℝ) : StepOn (after p r) (slit p) := by
  refine ⟨{cut p r}, finite_singleton _, fun x hx y hy h ↦ ?_⟩
  rw [on_slit _ _ hx, on_slit _ _ hy]
  simp only [h (cut p r) rfl]

lemma step_after_add (r j : ℝ) :
    StepOn (fun u ↦ after p r (u + j)) (slit p) :=
  (step_after p (r-j)).congr (fun _ _ ↦ (after_move ..).symm)

/-- Integration over one period, retaining integrability. -/
structure Totals (f : ℝ → ℝ) (c : ℝ) : Prop where
  int : IntegrableOn f (slit p)
  eq : (∫ u in slit p, f u) = c

namespace Totals

variable {f g : ℝ → ℝ} {a b : ℝ}

lemma const (c : ℝ) : Totals p (fun _ ↦ c) (logP p * c) := by
  constructor <;> unfold slit
  · exact (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
  · rw [setIntegral_const, Real.volume_real_Ioc, sub_neg_eq_add, zero_add,
      max_eq_left (logP_pos p).le, smul_eq_mul]

lemma zero : Totals p (fun _ ↦ 0) 0 := by simpa using const p 0

variable {p}

section
omit [Fact p.Prime]

lemma congr (hf : Totals p f a) (h : EqOn f g (slit p)) :
    Totals p g a :=
  ⟨hf.int.congr_fun h measurableSet_Ioc,
    (setIntegral_congr_fun measurableSet_Ioc h.symm).trans hf.eq⟩

lemma add (hf : Totals p f a) (hg : Totals p g b) :
    Totals p (fun u ↦ f u + g u) (a + b) :=
  ⟨hf.int.add hg.int, by rw [integral_add hf.int hg.int, hf.eq, hg.eq]⟩

lemma sub (hf : Totals p f a) (hg : Totals p g b) :
    Totals p (fun u ↦ f u - g u) (a - b) :=
  ⟨hf.int.sub hg.int, by rw [integral_sub hf.int hg.int, hf.eq, hg.eq]⟩

lemma mul (hf : Totals p f a) (d : ℝ) :
    Totals p (fun u ↦ d * f u) (d * a) :=
  ⟨hf.int.const_mul d, by rw [integral_const_mul, hf.eq]⟩

lemma sum {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ} {c : ι → ℝ}
    (hf : ∀ i, Totals p (f i) (c i)) :
    Totals p (fun u ↦ ∑ i, f i u) (∑ i, c i) := by
  constructor
  · exact integrable_finsetSum _ (fun i _ ↦ (hf i).int)
  · rw [integral_finsetSum _ (fun i _ ↦ (hf i).int)]
    exact Finset.sum_congr rfl (fun i _ ↦ (hf i).eq)

end

end Totals

lemma totals_after (r : ℝ) :
    Totals p (fun u ↦ (after p r u : ℝ)) (r + logP p) := by
  have aux :
      Totals p ((Iic (cut p r)).indicator fun _ ↦ 1) (cut p r + logP p) := by
    constructor <;> unfold slit
    · exact Integrable.indicator
        (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
        measurableSet_Iic
    · rw [setIntegral_indicator measurableSet_Iic, setIntegral_const, Ioc_inter_Iic,
        min_eq_right (cut_mem p r).2.le, Real.volume_real_Ioc,
        max_eq_left (sub_nonneg.mpr (cut_mem p r).1), smul_eq_mul, mul_one, sub_neg_eq_add]
  have := (Totals.const p (after p r 0)).add aux
  rw [show _ + (cut p r + logP p) = _ from ?_] at this
  · refine this.congr ?_
    intro u hu
    simp [indicator, on_slit _ _ hu]
  · unfold cut; ring

lemma totals_after_add (r j : ℝ) :
    Totals p (fun u ↦ (after p r (u + j) : ℝ)) (r - j + logP p) := by
  simp_rw [after_move]
  exact totals_after p _

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
