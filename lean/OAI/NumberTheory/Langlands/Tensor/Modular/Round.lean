module

public import OAI.NumberTheory.Langlands.Tensor.Modular.Bits
public import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-!
# Clearing denominators and rounding to lattices
-/

public section

namespace OAI.NumberTheory.Langlands.Tensor.Modular
open NumberField

theorem exists_cost (x : ℝ) : ∃ b : ℝ, 0 ≤ b ∧ x ≤ (2 : ℝ) ^ b := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt x (by norm_num : (1 : ℝ) < 2)
  exact ⟨n, by positivity, by simpa using hn.le⟩

variable {K : Type} [Field K]

theorem arch_two_zpow (d : ℤ) : Arch ((2 : K)^d) d := by
  intro σ
  simp [map_ofNat]

theorem denom_two_zpow [CharZero K] (d : ℤ) : Denom ((2 : K)^d) (-d) := by
  rw [← Int.cast_neg, Denom, Int.floor_intCast, ← zpow_add₀ (by norm_num),
    neg_add_cancel, zpow_zero]
  exact isIntegral_one

variable [NumberField K] {ι : Type*} [Finite ι]

theorem exists_arch (x : ι → K) : ∃ b : ℝ, 0 ≤ b ∧ ∀ i, Arch (x i) b := by
  obtain ⟨M, hM⟩ := Finite.exists_le fun p : ι × (K →+* ℂ) => ‖p.2 (x p.1)‖
  obtain ⟨b, hb, h⟩ := exists_cost M
  exact ⟨b, hb, fun i σ => (hM (i, σ)).trans h⟩

theorem exists_bits (x : ι → K) (hx : ∀ i, IsIntegral ℤ (x i)) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ i, Bits (x i) b := by
  obtain ⟨b, hb, h⟩ := exists_arch x
  exact ⟨_, hb, fun i => ⟨(denom_zero_cost.mpr (hx i)).mono hb, h i⟩⟩

theorem clear (x : ι → K) :
    ∃ d : K, d ≠ 0 ∧ IsIntegral ℤ d ∧ ∀ i, IsIntegral ℤ (d * x i) := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (𝓞 K)) x
  refine ⟨b.val, ?_, b.val.property, fun i => ?_⟩
  · simp
  obtain ⟨z, hz⟩ := hb i
  rw [Algebra.smul_def] at hz
  change IsIntegral ℤ (algebraMap (𝓞 K) K b.val * x i)
  rw [← hz]
  exact z.property

private theorem arch_fract (q : ℚ) : Arch ((q : K) - ⌊q⌋) 0 := by
  intro σ
  rw [show (q : K) - ⌊q⌋ = ((q - ⌊q⌋ : ℚ) : K) by push_cast; rfl,
    map_ratCast, Complex.norm_ratCast, Real.rpow_zero]
  exact_mod_cast (abs_le.mpr (show -(1 : ℚ) ≤ q - ⌊q⌋ ∧ q - ⌊q⌋ ≤ 1 by
    constructor
    · linarith [Int.floor_le q]
    · linarith [Int.lt_floor_add_one q]))

theorem exists_split (K : Type) [Field K] [NumberField K] :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x : K, ∃ y, Denom y 0 ∧ Arch (x - y) c := by
  let e := integralBasis K
  let I := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
  obtain ⟨b, hb, h⟩ := exists_arch e
  obtain ⟨d, hd, hcard⟩ := exists_cost (Fintype.card I)
  refine ⟨d+b, add_nonneg hd hb, fun x => ?_⟩
  let q : I → ℚ := e.repr x
  refine ⟨∑ i : I, (⌊q i⌋ : K) * e i, Denom.sum (fun i _ => ?_), ?_⟩
  · rw [denom_zero_cost]
    have hi : IsIntegral ℤ (e i) := by
      rw [show e = integralBasis K from rfl, integralBasis_apply]
      exact ((RingOfIntegers.basis K) i).property
    exact (isIntegral_algebraMap).mul hi
  have xe : x = ∑ i : I, (q i : K) * e i := by
    simpa [q, smul_eq_mul, Algebra.smul_def] using (e.sum_repr x).symm
  rw [xe, ← Finset.sum_sub_distrib]
  apply Arch.sum_const _ (by rwa [Finset.card_univ])
  intro i _
  rw [← sub_mul]
  simpa using (arch_fract (q i)).mul (h i)

/-- Round to prescribed denominator. -/
theorem exists_round (K : Type) [Field K] [NumberField K] :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (d : ℝ) (x : K), ∃ y, Denom y d ∧ Arch (x - y) (c-d) := by
  obtain ⟨c, hc, h⟩ := exists_split K
  refine ⟨c+1, by linarith, fun d x => ?_⟩
  obtain ⟨z, hz, ha⟩ := h (2^⌊d⌋ * x)
  refine ⟨2^(-⌊d⌋) * z, ((denom_two_zpow _).mul hz).mono ?_, ?_⟩
  · push_cast; linarith [Int.floor_le d]
  have t := (arch_two_zpow (-⌊d⌋)).mul ha
  rw [mul_sub, ← mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, one_mul] at t
  exact t.mono (by push_cast; linarith [Int.lt_floor_add_one d])

/-- Replace an arbitrary scalar by one of controlled Bits up to high precision. -/
theorem exists_reduce (K : Type) [Field K] [NumberField K] :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (d : ℝ), 0 ≤ d → ∀ x : K,
      ∃ y, Bits y (c+d) ∧ Error (x-y) (-d) := by
  obtain ⟨c, hc, h⟩ := exists_round K
  refine ⟨c+1, by linarith, fun d hd x => ?_⟩
  obtain ⟨z, hz, ha⟩ := h (-d) x
  obtain ⟨y, hy, hb⟩ := h (c+d) (x-z)
  refine ⟨y, ⟨hy.mono (by linarith), ?_⟩, z, hz, ?_⟩
  · rw [← sub_sub_cancel (x-z) y]
    exact (ha.sub (hb.mono (by linarith))).mono (by linarith)
  · rw [sub_right_comm]
    exact hb.mono (by linarith)

/-! ### Digit palettes -/

@[expose] section
/-- All numbers satisfying p are subset sums of one palette of size ≤ M. -/
def Palette (p : K → Prop) (M : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (w : I → K), (Fintype.card I : ℝ) ≤ M ∧
    ∀ x, p x → ∃ f : I → K, (∀ i, f i = 0 ∨ f i = 1) ∧ ∑ i, w i * f i = x

end

namespace Palette
variable {p q r : K → Prop} {M N : ℝ}
omit [NumberField K] in
theorem mono (h : Palette p M) (hqp : ∀ x, q x → p x) (le : M ≤ N) : Palette q N := by
  obtain ⟨I, _, w, hw, h⟩ := h
  exact ⟨I, _, w, hw.trans le, fun x hx => h x (hqp x hx)⟩

omit [NumberField K] in
theorem combine (h : Palette p M) (k : Palette q N)
    (split : ∀ x, r x → ∃ y, p y ∧ q (x-y)) :
    Palette r (M+N) := by
  obtain ⟨I, _, u, hu, h⟩ := h
  obtain ⟨J, _, v, hv, k⟩ := k
  refine ⟨I ⊕ J, inferInstance, Sum.elim u v, ?_, fun x hx => ?_⟩
  · rw [Fintype.card_sum, Nat.cast_add]; exact add_le_add hu hv
  obtain ⟨y, hp, hq⟩ := split x hx
  obtain ⟨f, hf, ef⟩ := h y hp
  obtain ⟨g, hg, eg⟩ := k (x-y) hq
  exact ⟨Sum.elim f g, by rintro (i|j); exact hf i; exact hg j,
    by simp [Fintype.sum_sum_type, ef, eg]⟩

private theorem thin (K : Type) [Field K] [NumberField K] (C : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ d a : ℝ, d+a ≤ C →
      Palette (fun x : K => Denom x d ∧ Arch x a) M := by
  classical
  let S := {x : K | IsIntegral ℤ x ∧ Arch x C}
  have hf : S.Finite := Embeddings.finite_of_norm_le K ℂ _
  let := hf.fintype
  refine ⟨Fintype.card S, by positivity, fun d a h =>
    ⟨S, _, fun i => (2^⌊d⌋)⁻¹ * (i : K), le_rfl, ?_⟩⟩
  rintro x ⟨hx, ha⟩
  let i : S := ⟨2^⌊d⌋ * x, hx,
    ((arch_two_zpow _).mul ha).mono (by linarith [Int.floor_le d])⟩
  refine ⟨fun j => if i=j then 1 else 0, by intro j; dsimp; split; exact .inr rfl; exact .inl rfl, ?_⟩
  simpa [i] using inv_mul_cancel_left₀ (show (2 : K)^⌊d⌋ ≠ 0 from zpow_ne_zero _ (by norm_num)) x

end Palette

/-- A linear number of colors suffices. -/
theorem palette_bits (K : Type) [Field K] [NumberField K] :
    ∃ C, 0 ≤ C ∧ ∀ b, 0 ≤ b → Palette (fun x : K => Bits x b) (C*(b+1)) := by
  obtain ⟨c, hc, round⟩ := exists_round K
  obtain ⟨M, hM, thin⟩ := Palette.thin K (c+2)
  have main (n : ℕ) (d a : ℝ) (le : d+a ≤ n) :
      Palette (fun x : K => Denom x d ∧ Arch x a) ((n+1)*M) := by
    induction n generalizing a with
    | zero =>
      simpa using thin d a (by push_cast at le; linarith)
    | succ n ih =>
      by_cases h : d+a ≤ c+2
      · apply (thin d a h).mono (fun _ => id)
        nlinarith [show (0 : ℝ) ≤ n.succ by positivity]
      push_cast at le ⊢
      rw [add_mul, one_mul, add_comm _ M]
      apply (thin (c+1-a) (a+1) (by linarith)).combine (ih (a-1) (by linarith))
      rintro x ⟨hx, ha⟩
      obtain ⟨y, hy, hb⟩ := round (c+1-a) x
      refine ⟨y, ⟨hy, ?_⟩, hx.sub (hy.mono (by linarith)), hb.mono (by linarith)⟩
      rw [← sub_sub_cancel x y]
      exact ha.sub (hb.mono (by linarith))
  refine ⟨2*M, by positivity, fun b hb =>
    (main _ b b (Nat.le_ceil (b+b))).mono (fun x h => ⟨h.denom, h.arch⟩) ?_⟩
  nlinarith [mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (add_nonneg hb hb)).le hM]

end OAI.NumberTheory.Langlands.Tensor.Modular
