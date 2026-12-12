module

public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Dyadic
public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Basic

/-!
## Observations and complete operator bounds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight
open scoped Kronecker BigOperators

variable {K : Type} [Field K]
variable {I X Y Z : Type} [Fintype I] [Fintype X] [Fintype Y]

section
variable [Nonempty X]

/-- Observed size -/
def obs (c : LocalIndex K) (x : X → K) : ℝ :=
  match c with
  | none => Finset.univ.sup' Finset.univ_nonempty (fun i => dy (x i))
  | some σ => eu (σ ∘ x)

lemma obs_none_le {x : X → K} {a : ℝ} : obs none x ≤ a ↔ ∀ i, dy (x i) ≤ a := by
  simp [obs]

lemma dy_le_obs (x : X → K) (i) : dy (x i) ≤ obs none x := obs_none_le.mp le_rfl i

lemma obs_nn (c : LocalIndex K) (x : X → K) : 0 ≤ obs c x := by
  cases c with
  | none => exact (dy_nn _).trans (dy_le_obs x (Classical.arbitrary _))
  | some _ => exact eu_nonneg _

@[simp] lemma obs_zero (c : LocalIndex K) : obs c (0 : X → K) = 0 := by
  cases c with
  | none => exact le_antisymm (obs_none_le.mpr (by simp)) (obs_nn ..)
  | some σ => rw [obs, show σ ∘ (0 : X → K) = (0 : X → ℂ) by ext; simp, eu_zero]

variable [NumberField K]

lemma obs_unit (c : LocalIndex K) : obs c (1 : Unit → K) = 1 := by
  cases c with
  | none => simp [obs]
  | some σ =>
    rw [obs]
    apply (sq_eq_sq₀ (eu_nonneg _) zero_le_one).mp
    rw [eu_sq]
    simp

lemma obs_sum (c : LocalIndex K) (x : I → X → K) :
    obs c (∑ i, x i) ≤ ∑ i, obs c (x i) := by
  cases c with
  | none =>
    rw [obs_none_le]
    intro j
    rw [Finset.sum_apply]
    refine dy_sum (Finset.sum_nonneg fun i _ => obs_nn ..) fun i =>
      (dy_le_obs (x i) j).trans (Finset.single_le_sum (fun i _ => obs_nn ..) (Finset.mem_univ i))
  | some σ =>
    rw [obs, show σ ∘ ∑ i, x i = ∑ i, σ ∘ x i by ext; simp]
    exact eu_sum ..

end

/-- Bounds for deterministic operators -/
def Safe (c : LocalIndex K) (M : Matrix X Y K) (b : ℝ) : Prop :=
  match c with
  | none => 0 ≤ b ∧ ∀ i j, dy (M i j) ≤ b
  | some σ => Op (M.map σ) b

lemma Safe.nn {c : LocalIndex K} {M : Matrix X Y K} {b : ℝ} (h : Safe c M b) : 0 ≤ b := by
  cases c <;> exact h.1

lemma Safe.col (c : LocalIndex K) [Nonempty X] (x : X → K) :
    Safe c (Matrix.of fun i (_ : Unit) => x i) (obs c x) := by
  cases c with
  | none => exact ⟨obs_nn .., fun i _ => dy_le_obs x i⟩
  | some σ => exact Op.col (σ ∘ x)

omit [Fintype X] [Fintype Y] in
lemma policy_map [DecidableEq Y] (f : X → Y) (σ : K →+* ℂ) :
    (policy K f).map σ = policy ℂ f := by
  ext
  simp [policy, apply_ite σ]

lemma Safe.policy [DecidableEq Y] [NumberField K] (c : LocalIndex K)
    {f : X → Y} (hf : Function.Injective f) : Safe c (policy K f) 1 := by
  cases c with
  | none =>
    refine ⟨zero_le_one, fun i j => ?_⟩
    simp only [ThermalPrice.policy, Matrix.of_apply]
    split <;> simp
  | some σ => rw [Safe, policy_map]; exact Op.policy hf

/-- Bounds for randomized operators -/
def MeanBound (c : LocalIndex K) (M : I → Matrix X Y K) (b : ℝ) : Prop :=
  0 ≤ b ∧
  match c with
  | none => ∀ r i j, dy (M r i j) ≤ b
  | some σ => ∀ u, (∑ r, eu ((M r).map σ *ᵥ u) ^ 2) ≤ (Fintype.card I * b ^ 2) * eu u ^ 2

lemma Safe.cool {c : LocalIndex K} {M : Matrix X Y K} {b : ℝ} (h : Safe c M b) :
    MeanBound c (fun _ : Unit => M) b := by
  refine ⟨h.nn, ?_⟩
  cases c with
  | none => exact fun _ => h.2
  | some σ => intro u; simpa using (show Op _ _ from h).sq u

variable {c : LocalIndex K} {M : I → Matrix X Y K} {b : ℝ}

omit [Fintype X] in
lemma toss (σ : K →+* ℂ) (N : Matrix X Y K) (y) :
    σ ∘ (N *ᵥ y) = N.map σ *ᵥ (σ ∘ y) := by
  ext
  simp [Matrix.mulVec, dotProduct]

lemma MeanBound.sq [NumberField K] [Nonempty X] [Nonempty Y]
    (h : MeanBound c M b) (y) :
    ∑ r, obs c (M r *ᵥ y) ^ 2 ≤ Fintype.card I * (b * obs c y) ^ 2 := by
  cases c with
  | none =>
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_le_sum fun r _ => pow_le_pow_left₀ (obs_nn ..) (obs_none_le.mpr fun i =>
      dy_sum (mul_nonneg h.1 (obs_nn ..)) fun j =>
        (dy_mul ..).trans (mul_le_mul (h.2 r i j) (dy_le_obs ..) (dy_nn _) h.1)) _
  | some σ =>
    simp only [obs, toss, mul_pow, ← mul_assoc]
    exact h.2 _

variable [Fintype Z]

lemma eu_sq_slices (u : X × Z → ℂ) :
    eu u ^ 2 = ∑ z, eu (fun i => u (i,z)) ^ 2 := by
  simp only [eu_sq, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

lemma MeanBound.right [DecidableEq Z] (h : MeanBound c M b) :
    MeanBound c (fun r => M r ⊗ₖ (1 : Matrix Z Z K)) b := by
  refine ⟨h.1, ?_⟩
  cases c with
  | none =>
    rintro r ⟨i,z⟩ ⟨j,z'⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
    split
    · simpa using h.2 r i j
    · simpa using h.1
  | some σ =>
    have eq (r) : (M r ⊗ₖ (1 : Matrix Z Z K)).map σ =
        (M r).map σ ⊗ₖ (1 : Matrix Z Z ℂ) := by
      ext
      simp [Matrix.one_apply, apply_ite σ]
    intro u
    simp only [eq, eu_sq_slices, kronecker_one_mulVec]
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun z _ => h.2 _

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
