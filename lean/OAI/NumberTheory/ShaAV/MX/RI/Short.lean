module
public import OAI.NumberTheory.RankCircuits.EC.World
public import OAI.NumberTheory.ShaFiniteness.Green.Amb

/-!
# A uniform height bound for interpolation coefficients

The invariant `Short K S a x` records that `x` is rational over `K`,
integral outside a prescribed set `S` of finite residue characteristics,
and has absolute value everywhere at most `exp a`.

We use `Short` only where uniform house bounds are adequate, notably
for coefficients of a right inverse to origin packet evaluation and
coefficients of a perturbation preserving the right inverse equation.
-/

public section

namespace SAV.MX

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

/-- Uniform additive cost `a` and integrality outside `S`. -/
structure Short (K : OAI.NumberTheory.ShaFiniteness.Amb) (S : Set Nat.Primes) (a : ℝ) (x : ℂ) : Prop where
  mem : x ∈ K
  integral {p : Nat.Primes} (e : ℂ ≃+* Cp p) : p ∉ S → (World.fin e).v x ≤ 1
  bound (w : World) : w.v x ≤ Real.exp a

namespace Short

variable {K L : OAI.NumberTheory.ShaFiniteness.Amb} {S T : Set Nat.Primes} {a b : ℝ} {x y : ℂ} {ι : Type*}

lemma mono (hx : Short K S a x) (h : a ≤ b) : Short K S b x :=
  ⟨hx.mem, hx.integral, fun w ↦ (hx.bound w).trans (Real.exp_le_exp.mpr h)⟩

lemma scale (hx : Short K S a x) (hK : K ≤ L) (hS : S ⊆ T) : Short L T a x :=
  ⟨hK hx.mem, fun e hp ↦ hx.integral e fun hp' ↦ hp (hS hp'), hx.bound⟩

lemma zero : Short K S a 0 :=
  ⟨K.zero_mem, fun _ _ ↦ by simp, fun _ ↦ by simp [Real.exp_nonneg]⟩

lemma one : Short K S 0 1 :=
  ⟨K.one_mem, fun _ _ ↦ by simp, fun _ ↦ by simp⟩

lemma neg (hx : Short K S a x) : Short K S a (-x) := by
  refine ⟨K.neg_mem hx.mem, fun e h ↦ ?_, fun w ↦ ?_⟩
  · simpa using hx.integral e h
  · simpa using hx.bound w

lemma mul (hx : Short K S a x) (hy : Short K S b y) : Short K S (a+b) (x*y) := by
  refine ⟨K.mul_mem hx.mem hy.mem, fun e h ↦ ?_, fun w ↦ ?_⟩
  · rw [map_mul]
    exact mul_le_one₀ (hx.integral e h) ((World.fin e).v.nonneg _) (hy.integral e h)
  · rw [map_mul, Real.exp_add]
    exact mul_le_mul (hx.bound w) (hy.bound w) (w.v.nonneg _) (Real.exp_nonneg _)

lemma pow (hx : Short K S a x) (n : ℕ) : Short K S (n * a) (x^n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact ih.mul hx

lemma prod' {s : Finset ι} {f : ι → ℂ} {c : ι → ℝ}
    (hf : ∀ i ∈ s, Short K S (c i) (f i)) :
    Short K S (∑ i ∈ s, c i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Finset.prod_empty]; exact one
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    rw [Finset.forall_mem_insert] at hf
    exact hf.1.mul (ih hf.2)

lemma prod {s : Finset ι} {f : ι → ℂ} (hf : ∀ i ∈ s, Short K S a (f i)) :
    Short K S (s.card * a) (∏ i ∈ s, f i) := by
  simpa using prod' (c := fun _ ↦ a) hf

lemma add (hx : Short K S a x) (hy : Short K S a y) : Short K S (a+1) (x+y) := by
  refine ⟨K.add_mem hx.mem hy.mem, fun e h ↦ ?_, fun w ↦ ?_⟩
  · exact (Mist.Ultra.na x y).trans (max_le (hx.integral e h) (hy.integral e h))
  · apply le_trans ((w.v.add_le x y).trans (add_le_add (hx.bound w) (hy.bound w)))
    rw [Real.exp_add, ← mul_one (Real.exp a)]
    rw [mul_assoc, one_mul, ← mul_add]
    exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_nonneg _)

lemma sub (hx : Short K S a x) (hy : Short K S a y) : Short K S (a+1) (x-y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma sum' {s : Finset ι} {f : ι → ℂ} (c : ι → ℝ)
    (hc : ∑ i ∈ s, Real.exp (c i) ≤ Real.exp a)
    (hf : ∀ i ∈ s, Short K S (c i) (f i)) :
    Short K S a (∑ i ∈ s, f i) := by
  refine ⟨K.sum_mem fun i hi ↦ (hf i hi).mem, fun e h ↦ ?_, fun w ↦ ?_⟩
  · simpa using (World.fin e).v_sum s f zero_le_one fun i hi ↦ (hf i hi).integral e h
  · exact (w.v.sum_le _ _).trans ((Finset.sum_le_sum fun i hi ↦ (hf i hi).bound w).trans hc)

lemma sum {s : Finset ι} {f : ι → ℂ}
    (hc : (s.card : ℝ) ≤ Real.exp b) (hf : ∀ i ∈ s, Short K S a (f i)) :
    Short K S (a+b) (∑ i ∈ s, f i) := by
  refine sum' (fun _ ↦ a) ?_ hf
  rw [Finset.sum_const, nsmul_eq_mul, add_comm, Real.exp_add]
  exact mul_le_mul_of_nonneg_right hc (Real.exp_nonneg _)

lemma sum_univ [Fintype ι] {f : ι → ℂ}
    (hc : (Fintype.card ι : ℝ) ≤ Real.exp b) (hf : ∀ i, Short K S a (f i)) :
    Short K S (a+b) (∑ i, f i) :=
  sum hc (fun i _ ↦ hf i)

end Short

end SAV.MX
