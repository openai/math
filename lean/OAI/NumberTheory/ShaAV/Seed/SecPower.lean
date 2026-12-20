module
public import OAI.NumberTheory.ShaAV.Seed.SecBasic

/-!
# Products spanning section spaces
-/

public section

namespace SAV.AV

open OAI.NumberTheory.ShaFiniteness Submodule

variable (X : AV)

lemma sec_zero (n : ℕ) : X.sec n 0 = 1 := by
  ext f
  rw [mem_sec, mul_zero, X.forms_zero, show X.geo n 0 f = f by ext; simp [geo]]

lemma span_small_le {n l : ℕ} {act : AutC → X → X} {K : Amb} {H : ℝ} :
    span ℂ {f | X.SmallSec n l act K H f} ≤ X.sec n l :=
  span_le.mpr fun _ h => SmallSec.mem h

lemma smallSec_one (n : ℕ) (act : AutC → X → X) (K : Amb) :
    X.SmallSec n 0 act K 0 1 where
  mem := by rw [sec_zero]; exact Submodule.one_le.mp le_rfl
  cov := fun σ _ _ => by simp
  bound w x := by
    have : winf 0 w = 0 := by cases w <;> rfl
    simp [fee, meter, this]

lemma span_small_zero (n : ℕ) (act : AutC → X → X) (K : Amb) :
    X.sec n 0 ≤ span ℂ {f | X.SmallSec n 0 act K 0 f} := by
  rw [sec_zero, Submodule.one_le]
  exact subset_span (X.smallSec_one n act K)

variable [X.Standard] {n l k : ℕ}

lemma sec_coord (n l : ℕ) (i : X.ι) :
    (fun x => X.coord (n • x) i ^ l) ∈ X.sec n l := by
  rw [mem_sec]
  unfold geo
  simp_rw [← mul_pow]
  simpa only [Int.natAbs_natCast, natCast_zsmul] using! X.pow_mem (X.normer_mem n i) l

lemma exists_geo {f : X → ℂ} (h : f ∈ X.forms (n ^ 2 * l)) :
    ∃ g ∈ X.sec n l, X.geo n l g = f := by
  obtain ⟨g, rfl⟩ := (X.geoEquiv n l).surjective f
  exact ⟨g, h, rfl⟩

lemma sec_mul_eq (n l k : ℕ) :
    X.sec n l * X.sec n k = X.sec n (l + k) := by
  refine le_antisymm (mul_le.mpr fun _ hf _ hg => X.sec_mul hf hg) ?_
  have h : X.forms (n ^ 2 * (l + k)) ≤
      (X.sec n l * X.sec n k).map (X.geoLM n (l + k)) := by
    rw [mul_add, ← X.forms_mul, mul_le]
    intro f hf g hg
    obtain ⟨f, hf, rfl⟩ := X.exists_geo hf
    obtain ⟨g, hg, rfl⟩ := X.exists_geo hg
    exact ⟨f * g, mul_mem_mul hf hg, X.geo_mul ..⟩
  intro f hf
  obtain ⟨g, hg, e⟩ := h (X.mem_sec.mp hf)
  exact (X.geoEquiv _ _).injective e ▸ hg

lemma sec_add_le_span {s t u : Set (X → ℂ)} (hs : X.sec n l ≤ span ℂ s)
    (ht : X.sec n k ≤ span ℂ t) (mul : ∀ f ∈ s, ∀ g ∈ t, f * g ∈ u) :
    X.sec n (l + k) ≤ span ℂ u := by
  rw [← sec_mul_eq]
  calc
    _ ≤ span ℂ s * span ℂ t :=
      mul_le.mpr fun _ hf _ hg => mul_mem_mul (hs hf) (ht hg)
    _ ≤ _ := by
      rw [span_mul_span]
      exact span_mono (Set.mul_subset_iff.mpr mul)

variable [MetricKit] [X.Algebraic] {act : AutC → X → X} {K : Amb} {H J : ℝ}

lemma span_small_mul
    (hs : X.sec n l ≤ span ℂ {f | X.SmallSec n l act K H f})
    (ht : X.sec n k ≤ span ℂ {f | X.SmallSec n k act K J f}) :
    X.sec n (l + k) ≤ span ℂ {f | X.SmallSec n (l + k) act K (H + J) f} :=
  X.sec_add_le_span hs ht fun _ hf _ hg => SmallSec.mul hf hg

lemma span_small_pow
    (hs : X.sec n l ≤ span ℂ {f | X.SmallSec n l act K H f}) (k : ℕ) :
    X.sec n (l * k) ≤ span ℂ {f | X.SmallSec n (l * k) act K (k * H) f} := by
  induction k with
  | zero =>
      rw [mul_zero, Nat.cast_zero, zero_mul]
      exact X.span_small_zero ..
  | succ k ih =>
      rw [Nat.mul_succ, Nat.cast_succ, add_mul, one_mul]
      exact X.span_small_mul ih hs

end SAV.AV
