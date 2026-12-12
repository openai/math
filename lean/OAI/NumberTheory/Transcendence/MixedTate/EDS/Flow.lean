module

public import OAI.NumberTheory.Transcendence.MixedTate.EDS.More
public import OAI.NumberTheory.Transcendence.MixedTate.EDS.Stuffle

/-!
# The harmonic flow
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.EDS.T

open Curves

variable {k : Type*} [CommRing k] (t : k)

/-- Step-down substitutions. -/
def flow : T k ℕ →ₐ[k] T k ℕ :=
  subLetters fun i => X k i + t • (match i with
    | 0 => 1
    | j+1 => X k j)

@[simp] lemma flow_base : flow t (X k 0) = X k 0 + t • 1 :=
  subLetters_X ..

@[simp] lemma flow_next (i : ℕ) : flow t (X k (i+1)) = X k (i+1) + t • X k i :=
  subLetters_X ..

lemma flow_nil (P : T k ℕ) : flow t P [] = P [] + t * flow t (res 0 P) [] := by
  induction P using induct_left with
  | letter i => cases i <;> simp
  | add => simp only [map_add, coeff_add, mul_add, *]; abel
  | _ => simp [*, mul_add, mul_left_comm]

lemma flow_cons (P : T k ℕ) (i v) : flow t P (i::v) =
    t * flow t (res 0 P) (i::v) + flow t (res i P) v + t * flow t (res (i+1) P) v := by
  induction P using induct_left with
  | letter j =>
    cases j <;>
      simp only [map_mul, flow_base, flow_next, add_mul, smul_mul_assoc, one_mul, coeff_add,
        coeff_smul, coeff_X_cons, res_left, Nat.add_left_inj] <;>
      simp <;> split_ifs <;> simp [add_comm]
  | add => simp only [map_add, coeff_add, mul_add, *]; abel
  | _ => simp [*, mul_add, mul_left_comm]

lemma get_res (P : T k ℕ) (a) : (res a P).get = fun w => P (a::w) := funext (coeff_res a P)

lemma flow_stuffle (P : T k ℕ) (v) :
    ∃ f : Polynomial k, (∀ t, flow t P v = f.eval t) ∧
      ∀ j, f.coeff j = ss P (List.replicate j 0) v := by
  induction P using residual_induction generalizing v with
  | zero => exact ⟨0, by simp, fun _ => (by rw [ss_zero _ (by simp)]; simp)⟩
  | step P ih =>
    obtain ⟨f,F,F'⟩ := ih 0 v
    cases v with
    | nil =>
      refine ⟨Polynomial.C (P []) + Polynomial.X * f, ?_, ?_⟩
      · intro t; rw [flow_nil]; simp [F]
      · rintro (_|j) <;>
          simp [Polynomial.coeff_C, Polynomial.coeff_X_mul, F', List.replicate_succ]
    | cons i v =>
      obtain ⟨g,G,G'⟩ := ih i v
      obtain ⟨p,H,H'⟩ := ih (i+1) v
      refine ⟨Polynomial.X * f + g + Polynomial.X * p, ?_, ?_⟩
      · intro t; rw [flow_cons]; simp [F,G,H]
      · rintro (_|j)
        · simp [G']
        · simp [Polynomial.coeff_X_mul, F', G', H', get_res, List.replicate_succ]
          rw [ss_cons]; simp

set_option backward.isDefEq.respectTransparency false in
lemma flow_fix (P : T k ℕ) (v) (h : ∀ u, u ≠ [] → Pure u → ss P u v = 0) :
    flow t P v = P v := by
  obtain ⟨f,F,F'⟩ := flow_stuffle P v
  have hf : f = Polynomial.C (P v) := by
    ext j; cases j <;> simp [F', h, Pure]
  rw [F,hf]; simp

lemma harmonic_mod_pure {P : T k ℕ} (h : Harmonic P) : On Pure (flow t P - P) := by
  intro v hv
  by_contra hn
  exact hv (sub_eq_zero.mpr (flow_fix t P v (fun _ hu _ => h.extended hu hn)))

lemma harmonic_fix {P : T k ℕ} (h : Harmonic P) (hb : ∀ w, Binary w → P w = 0) :
    flow t P = P :=
  ext (fun v => flow_fix t P v (fun _ hu hp => h.all hb hu hp))

/-! ## Top effect on tests -/

lemma test_flow {α : Type*} (f g : α → ℕ → k)
    (h₀ : ∀ a, g a 0 = f a 0)
    (h₁ : ∀ a i, g a (i+1) = f a (i+1) + t * f a i)
    (v : List α) (P : T k ℕ) (hlen : On (fun w => w.length ≤ v.length) P) :
    test f v (flow t P) = test g v P := by
  induction hlen using On.induct with
  | word w hw =>
    induction w generalizing v with
    | nil => simp [W_nil]
    | cons i w ih =>
      cases v with
      | nil => simp at hw
      | cons a v =>
        simp only [List.length_cons, Nat.add_le_add_iff_right] at hw
        rw [W_cons, map_mul, test_left]
        cases i with
        | zero =>
          rw [flow_base, add_mul, smul_mul_assoc, one_mul, map_add, test_left,
              ih _ hw, map_smul, ih _ (by simp; omega), test_W g (a::v),
              pair_zero _ (a::v) w (by simp; omega), smul_zero, add_zero, h₀]
        | succ =>
          simp [add_mul, ih _ hw, h₁, mul_assoc]
  | _ => simp [*]

end OAI.NumberTheory.Transcendence.MixedTate.EDS.T
