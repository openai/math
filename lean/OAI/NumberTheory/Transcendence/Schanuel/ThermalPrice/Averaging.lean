module

public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Gain
public import OAI.NumberTheory.Transcendence.Tensor.Robust.Twirl

/-!
## Price gains from averaging a separated kernel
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

open Robust Robust.Twirl

lemma expect_post {Y B : Type} [Fintype Y] [Fintype B] [Fintype I]
    (m : B × Y → ℂ) {r s : ℝ} (hm : ∑ y, ∑ b, ‖m (b,y)‖ ≤ r)
    (w : I → B → ℂ) (hs : 0 ≤ s) (h : ∀ b, 𝔼 i, ‖w i b‖^2 ≤ s) :
    𝔼 i, eu (fun y => ∑ b, m (b,y) * w i b)^2 ≤ r^2 * s := by
  have hr : 0 ≤ r := (by positivity : (0:ℝ) ≤ ∑ y, ∑ b, ‖m (b,y)‖).trans hm
  simp_rw [eu_sq]
  rw [Finset.expect_sum_comm, sq, mul_assoc]
  refine le_trans (b := ∑ y, r * ∑ b, ‖m (b,y)‖ * s) (Finset.sum_le_sum fun y _ => ?_) ?_
  · have hy : ∑ b, ‖m (b,y)‖ ≤ r := le_trans
      (Finset.single_le_sum (f := fun y => ∑ b, ‖m (b,y)‖) (by intros; positivity)
        (Finset.mem_univ y)) hm
    refine le_trans (b := 𝔼 i, r * ∑ b, ‖m (b,y)‖ * ‖w i b‖^2)
      (Finset.expect_le_expect fun i _ => ?_) ?_
    · refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) _)
        (le_trans ?_ (mul_le_mul_of_nonneg_right hy (by positivity)))
      exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
        (by intros; positivity) (by intros; positivity)
        (by intros; rw [norm_mul]; exact le_of_eq (by ring))
    · rw [← Finset.mul_expect, Finset.expect_sum_comm]
      gcongr with b
      rw [← Finset.mul_expect]
      gcongr
      exact h b
  · simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    gcongr

variable [AddCommGroup X] [Fintype X]
variable {B : Type} [Fintype B] [Nonempty B] {LB : Layout Plane B}

lemma payout (hv : v.Tight)
    {x : X → K} (hx : NonzeroIntegral x)
    (H : AddSubgroup X) {n : ℝ} (hn : (Fintype.card H : ℝ) = 2^n)
    (bit : Binary LX) (indicate : K.subtype ∘ x = fun i => ind (i ∈ H))
    (j : X × B → ℂ)
    (free : (LX.prod LB).Pure j)
    (bin : ∀ p, j p = 0 ∨ j p = 1)
    (sep : ∀ i i' b, j (i,b) ≠ 0 → j (i',b) ≠ 0 → i - i' ∈ H → i = i')
    {P : B → ℂ} (send : ∀ b, ∑ i, (K.subtype ∘ x) i * j (i,b) = P b)
    {g r d : ℝ} (cash : Cash LB P g r d) :
    PriceGain v t LX x (g - (d - n/2)*t) := by
  obtain ⟨A,val,m,ready,mi,paid,deliver,mass⟩ := cash
  -- shifted query
  let js (s : Seed H) i b :=
    phase H s (i + -s.1.val) * j (i + -s.1.val,b)
  let k s : Matrix A.X X ℂ := Matrix.of fun a i => ∑ b, m (b,a) * js s i b
  have act s z : k s *ᵥ z =
      fun a => ∑ b, m (b,a) * (∑ i, run H s z i * j (i,b)) := by
    ext a
    simp only [Matrix.mulVec,dotProduct,k,Matrix.of_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Eq.symm (Fintype.sum_equiv (Equiv.addRight s.1.val) _ _ fun i => ?_)
    simp [js,run]
    ring
  refine stamp hv hx ready k ?_ ?_ ?_ ?_
  · intro s a i
    refine Subring.sum_mem _ fun b _ => mul_mem (mi _) (mul_mem ?_ ?_)
    · rcases bit.sign (phase H s) (i + -s.1.val) with e|e <;> simp [e]
    · rcases bin (i + -s.1.val,b) with e|e <;> simp [e]
  · intro s
    rw [act,indicate,run_ind,← indicate]
    ext
    simp_rw [send,mul_comm _ (P _),deliver]
  · intro s
    let R := (A.L.prod LX).prod LB
    have m' : Cost v R (fun z => m (z.2,z.1.1)) (val-g) :=
      (flatTest_iff.mp paid v hv).pull (fun _ _ _ h => ⟨h.2,h.1.1⟩)
    have loc : R.Local LX (fun z => z.1.2 + -s.1.val) :=
      fun _ _ _ h => bit.translate _ _ h.1.2
    have j' : R.Pure (fun z => js s z.1.2 z.2) :=
      ((bit.pure (phase H s)).pull loc).mul
        (free.pull (fun _ _ _ h => ⟨loc _ h,h.2⟩))
    exact ((m'.mul (Cost.pure j')).contract).mono (add_zero _).le
  · intro z
    simp_rw [act]
    refine le_trans (expect_post m mass _ (s := energy z / Fintype.card H)
      (div_nonneg (energy_nonneg _) (by positivity)) (fun b => ?_)) ?_
    · let S := Finset.univ.filter (fun i => j (i,b) ≠ 0)
      have e s : ∑ i, run H s z i * j (i,b) = ∑ i ∈ S, run H s z i := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases bin (i,b) with h|h <;> simp [h]
      simp_rw [e]
      exact expect_sq_sum_le H z S (fun i hi i' hi' =>
        sep i i' b (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hi').2)
    · have q : ((2:ℝ)^(n/2))^2 = (2:ℝ)^n := by
        rw [sq, ← Real.rpow_add (by norm_num : (0:ℝ)<2), add_halves]
      rw [Real.rpow_sub (by norm_num : (0:ℝ)<2), div_pow, q, hn,eu_sq,energy]
      exact le_of_eq (by ring)

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
