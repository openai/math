module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace OAI.NumberTheory.ShaFiniteness

variable {B : Type*}

structure IsFee (f : (B → ℝ) → ℝ) : Prop where
  cont : Continuous f
  mono : Monotone f
  concave : ConcaveOn ℝ Set.univ f
  at_zero : 0 ≤ f 0

namespace IsFee
variable {f g : (B → ℝ) → ℝ}

lemma nonneg (hf : IsFee f) {x} (hx : 0 ≤ x) : 0 ≤ f x :=
  hf.at_zero.trans (hf.mono hx)

lemma proj (b : B) : IsFee (fun x => x b) where
  cont := continuous_apply b
  mono _ _ h := h b
  concave := ⟨convex_univ, by intros; rfl⟩
  at_zero := le_rfl

lemma const {k : ℝ} (hk : 0 ≤ k) : IsFee (fun _ : B → ℝ => k) where
  cont := continuous_const
  mono := monotone_const
  concave := concaveOn_const _ convex_univ
  at_zero := hk

lemma add (hf : IsFee f) (hg : IsFee g) : IsFee (fun x => f x + g x) where
  cont := hf.cont.add hg.cont
  mono := hf.mono.add hg.mono
  concave := hf.concave.add hg.concave
  at_zero := add_nonneg hf.at_zero hg.at_zero

lemma const_mul (hf : IsFee f) {k : ℝ} (hk : 0 ≤ k) : IsFee (fun x => k * f x) where
  cont := continuous_const.mul hf.cont
  mono _ _ h := mul_le_mul_of_nonneg_left (hf.mono h) hk
  concave := hf.concave.smul hk
  at_zero := mul_nonneg hk hf.at_zero

lemma mul_const (hf : IsFee f) {k : ℝ} (hk : 0 ≤ k) : IsFee (fun x => f x * k) := by
  simpa only [mul_comm k] using hf.const_mul hk

lemma div_const (hf : IsFee f) {k : ℝ} (hk : 0 ≤ k) : IsFee (fun x => f x / k) := by
  simpa only [div_eq_mul_inv] using hf.mul_const (inv_nonneg.mpr hk)

lemma sum {ι : Type*} {h : ι → (B → ℝ) → ℝ} {s : Finset ι}
    (hh : ∀ i ∈ s, IsFee (h i)) : IsFee (fun x => ∑ i ∈ s, h i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact const le_rfl
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hh i (Finset.mem_insert_self ..)).add
      (ih (fun j hj => hh _ (Finset.mem_insert_of_mem hj)))

end IsFee
end OAI.NumberTheory.ShaFiniteness
