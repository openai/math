module

public import OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.OrderTheory

/-!
# Local frames for a divisor
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

variable {F : Type} [Field F] [Algebra K F]

/-- Local equations, used to express section evaluations in local frames. -/
structure Frame (D : Divisor F) where
  u : Place F → F
  ne (P) : u P ≠ 0
  ord (P) : P.ord (u P) = D P

namespace Frame

variable {D : Divisor F} (T : Frame D) {f : F}

theorem exists_frame (D : Divisor F) : Nonempty (Frame D) :=
  ⟨⟨fun P => (P.exists_ord_eq (D P)).choose,
    fun P => (P.exists_ord_eq _).choose_spec.1,
    fun P => (P.exists_ord_eq _).choose_spec.2⟩⟩

theorem ord_mul (P : Place F) (hf : f ≠ 0) :
    P.ord (T.u P * f) = D P + P.ord f := by
  rw [P.ord_mul (T.ne P) hf, T.ord]

theorem reg (P : Place F) (hf : f ∈ space D) : P.Reg (T.u P * f) := by
  by_cases h : f = 0
  · simp [h]
  rw [Place.Reg, T.ord_mul P h]
  have := (mem_space h).mp hf P
  omega

/-- Evaluation (intended for functions in the space). -/
def eval (P : Place F) (f : F) : K := P.res (T.u P * f)

theorem eval_zero (P : Place F) : T.eval P 0 = 0 := by simp [eval]

variable [DivisorTheory] [IsCurve F]

theorem eval_ne_zero (P : Place F) (hf : f ≠ 0) :
    T.eval P f ≠ 0 ↔ -P.ord f = D P := by
  rw [eval, P.res_ne_zero_iff, and_iff_right (mul_ne_zero (T.ne P) hf), T.ord_mul P hf]
  omega

open Filter in
theorem eventually_eval (hf : f ≠ 0) :
    ∀ᶠ P : Place F in cofinite, T.eval P f ≠ 0 := by
  have d : ∀ᶠ P : Place F in cofinite, D P = 0 :=
    (D.support.finite_toSet).subset (fun _ h => Finsupp.mem_support_iff.mpr h)
  filter_upwards [eventually_ord_eq_zero f, d] with P hp hd
  rw [T.eval_ne_zero P hf, hp, hd, neg_zero]

theorem exists_eval_iff :
    (∃ P, T.eval P f ≠ 0) ↔ f ≠ 0 := by
  constructor
  · rintro ⟨P, h⟩ rfl
    exact h (T.eval_zero P)
  · intro h
    exact (T.eventually_eval h).exists

theorem all_zero_iff :
    (∀ P, T.eval P f = 0) ↔ f = 0 := by
  simpa using not_congr (T.exists_eval_iff (f := f))

theorem eval_smul (P : Place F) (c : K) (hf : f ∈ space D) :
    T.eval P (c • f) = c * T.eval P f := by
  unfold eval
  rw [Algebra.smul_def, mul_left_comm, P.res_mul (P.reg_algebraMap _) (T.reg P hf),
    P.res_algebraMap]

theorem eval_sum (P : Place F) {ι : Type*} [Fintype ι] (f : ι → F) (hf : ∀ i, f i ∈ space D) :
    T.eval P (∑ i, f i) = ∑ i, T.eval P (f i) := by
  unfold eval
  rw [Finset.mul_sum]
  exact P.res_sum (fun i _ => T.reg P (hf i))

theorem eval_ratio {P : Place F} {g : F}
    (hf : f ∈ space D) (ne : T.eval P g ≠ 0) :
    P.Reg (f/g) ∧ P.res (f/g) = T.eval P f / T.eval P g := by
  have og := (P.res_ne_zero_iff.mp ne).2
  have r := T.reg P hf
  rw [← mul_div_mul_left _ _ (T.ne P)]
  refine ⟨?_, P.res_div r og.le⟩
  rw [div_eq_mul_inv]
  exact P.reg_mul r (P.reg_inv_iff.mpr og.le)

end Frame
end OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus
