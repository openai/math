module

public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.LogPrice
public import OAI.NumberTheory.Transcendence.PeriodRelations.ModularFlow.Kernel

/-!
# Lower bounds on price gains from random matrix estimates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

open PeriodRelations.ModularFlow PeriodRelations.TensorCost

variable [Fintype X] [Nonempty X]

def PriceGain (v : Profile) (t : ℝ) (L : Layout Plane X) (x : X → K) (gain : ℝ) : Prop :=
  ∃ (A : Type) (_ : Finite A) (_ : Nonempty A) (N : Layout Plane A) (y : A → K),
    NonzeroIntegral y ∧ ∀ σ (P : LocalPrice v (some σ) t), P.log N y - frost v N y ≤
      P.log L x - gain * Real.log 2

lemma rate {A : Reso} {val r : ℝ} (hv : v.Tight) (h : A.Ready val r) :
    (2:ℝ)^val ≤ A.price v := by
  have hp : 0 < A.price v := by
    apply lt_of_le_of_ne (v.nonneg _ _)
    intro h0
    change 0 = A.price v at h0
    obtain ⟨B,q,hB,hg⟩ := h 1 zero_lt_one
    obtain ⟨n, hn, g⟩ := ((eventually_gt_atTop 0).and hg).exists
    have hh := g.price_le hv.good
    rw [Reso.price_pow, hB.2 v hv, Reso.price_pow, ← h0, zero_pow hn.ne', zero_mul] at hh
    exact not_lt_of_ge hh (by positivity)
  have e : (2:ℝ) ^ Real.logb 2 (A.price v) = A.price v :=
    Real.rpow_logb (by norm_num) (by norm_num) hp
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (h.lower hv e.symm)).trans e.le

lemma stamp [Fintype I] [Nonempty I] (hv : v.Tight)
    {x : X → K} (hx : NonzeroIntegral x) {A : Reso} {val gain r b : ℝ}
    (ready : A.Ready val r) (k : I → Matrix A.X X ℂ)
    (ki : ∀ i a j, k i a j ∈ Reso.ints)
    (send : ∀ i, k i *ᵥ (K.subtype ∘ x) = A.T)
    (paid : ∀ i, Cost v (A.L.prod LX) (vec (k i)) (val - gain))
    (rms : ∀ z, 𝔼 i, eu (k i *ᵥ z) ^ 2 ≤ ((2:ℝ)^b)^2 * eu z ^ 2) :
    PriceGain v t LX x (gain - b*t) := by
  change ∀ i a j, ∃ n : ℤ, Int.cast n = k i a j at ki
  choose m hm using ki
  let M i : Matrix A.X X K := Matrix.of fun a j => m i a j
  have lift (σ : K →+* ℂ) i : (M i).map σ = k i := by ext; simp [M,hm]
  have sent i : K.subtype ∘ (M i *ᵥ x) = A.T := by rw [toss, lift, send]
  let i₀ : I := Classical.arbitrary _
  let y := M i₀ *ᵥ x
  have out : (2:ℝ)^val ≤ cold v A.L y := by
    rw [cold,sent]
    exact rate hv ready
  have hy : y ≠ 0 := by
    intro e
    rw [e,cold_zero] at out
    exact not_lt_of_ge out (by positivity)
  refine ⟨_,inferInstance,inferInstance,A.L,y,⟨hy,fun a => ?_⟩, fun σ P => ?_⟩
  · exact IsIntegral.sum _ (fun j _ => (isIntegral_intCast _).mul (hx.int j))
  · have trade : Transform v (some σ) t LX x A.L y (2^(val-gain) * ((2:ℝ)^b)^t) := by
      refine .random M (fun i => ?_) ⟨by positivity, fun z => ?_⟩ (fun i => ?_)
      · have h := paid i; rw [← lift K.subtype] at h; exact h
      · simp_rw [lift]
        rw [mul_assoc, ← Fintype.card_mul_expect]
        exact mul_le_mul_of_nonneg_left (rms z) (by positivity)
      · exact funext fun j => K.subtype.injective
          (congrFun ((sent i).trans (sent i₀).symm) j)
    have p : P.log A.L y ≤
        Real.log 2 * (val - gain) + Real.log 2 * b * t + P.log LX x := by
      rw [← Real.exp_le_exp, Real.exp_add, Real.exp_add,
        ← Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
        mul_assoc _ b t, ← Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
        Real.rpow_mul (by norm_num : (0:ℝ)≤2), P.exp_log _ hy, P.exp_log _ hx.ne]
      exact P.pay trade
    have d := Real.log_le_log (by positivity) out
    rw [Real.log_rpow (by norm_num)] at d
    unfold frost
    linarith only [d,p]

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
