module

public import OAI.NumberTheory.Langlands.Tensor.Law
public import OAI.NumberTheory.Langlands.Tensor.Placement.Exterior

/-! # Routing the exterior split -/

noncomputable section
@[expose] public section
namespace OAI.NumberTheory.Langlands.Tensor.Placement

variable {X K I U R α : Type} [Field K]
variable {p : Price X K} {τ : Tariff K}

def leg (x : X) (A : Format X α) : Format X (I × α) := (.prod (.single x) A)

def dim (α : Type) : ℝ := Real.log (Nat.card α)

open Classical in
/-- The law properties used by the proof. -/
structure Rules (p : Price X K) (τ : Tariff K) : Prop extends p.Law τ where
  same (x : X) : p.gap τ x x = 0
  symm (x y : X) : p.gap τ x y = p.gap τ y x
  act_int {α β γ} [Finite α] [Finite β] [Finite γ] (x : X) (C : Format X γ)
    (t : α × γ → K) (M : β → α → ℤ) :
    p.eval (leg x C) (act (Matrix.of fun i j => (M i j : K)) t) ≤ p.eval (leg x C) t
  wire (R : Type) [Finite R] [Nonempty R] (x y : X) :
    p.eval (.diag {x, y} (by simp)) (fun _ : R => (1 : K)) = ↑(p.gap τ x y * dim R)
  fold (s : Finset X) (hs : s.Nonempty) {α} [Finite α] (A : Format X α)
    (h : A.On s) (t v : α → K) :
    p.eval A (t+v) ≤ max (p.eval A t) (p.eval A v) + ↑(p.width τ s * Real.log 2)

variable [Fintype I] [Fintype U] [Fintype R] [Finite α]

def route (C : I → R → U → ℤ) (t : I × α → K) (z : I × R × R × α) : K :=
  ∑ u, (C z.1 z.2.1 u : K) * ∑ j, (C j z.2.2.1 u : K) * t (j, z.2.2.2)

def swap (v : I × R × R × α → K) (z : I × R × R × α) : K :=
  v (z.1, z.2.2.1, z.2.1, z.2.2.2)

namespace Rules

def exch (α β γ : Type) : α × β × γ ≃ β × α × γ where
  toFun z := (z.2.1, z.1, z.2.2)
  invFun z := (z.2.1, z.1, z.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

lemma eval_swap (p : Price X K) (z x y : X) (A : Format X α) (v : I × R × R × α → K) :
    p.eval (leg z (leg x (leg y A))) (swap v) = p.eval (leg z (leg y (leg x A))) v := by
  refine p.eval_equiv (Equiv.prodCongr (.refl _) (exch ..)) ?_ (fun _ => rfl)
  exact fun _ _ _ => and_congr_right' and_left_comm

lemma swap_two (p : Price X K) (z x : X) (A : Format X α) (v : I × R × α → K) :
    p.eval (leg x (leg z A)) (fun b => v (b.2.1, b.1, b.2.2)) =
      p.eval (leg z (leg x A)) v := by
  exact p.eval_equiv (exch ..) (fun _ _ _ => and_left_comm) (fun _ => rfl)

variable (h : Rules p τ)
include h

lemma generate (z x : X) (A : Format X α) (t : U × α → K)
    (M : I → R → U → ℤ) :
    p.eval (leg z (leg x A)) (fun b => ∑ u, (M b.1 b.2.1 u : K) * t (u, b.2.2)) ≤
      p.eval (leg z A) t + ↑(p.gap τ z x * dim R) := by
  rw [← swap_two]
  refine (h.move z x _ _).trans (add_le_add_left ?_ _)
  refine le_trans ?_ (h.act_int z A t (fun b : R × I => M b.2 b.1))
  apply le_of_eq
  refine p.eval_equiv (Equiv.prodAssoc R I α).symm ?_ ?_
  · intro w b b'
    simp [leg, Prod.ext_iff, imp_and, and_assoc]
  · intro b
    simp [act, finsum_eq_sum_of_fintype]

lemma route_le (z x y w : X) (A : Format X α) (C : I → R → U → ℤ)
    (t : I × α → K) :
    p.eval (leg z (leg x (leg y A))) (route C t) ≤ p.eval (leg w A) t +
      ↑(p.gap τ w y * dim R + p.gap τ w z * dim U + p.gap τ z x * dim R) := by
  let v (b : U × R × α) := ∑ j, (C j b.2.1 b.1 : K) * t (j, b.2.2)
  rw [WithBot.coe_add, ← add_assoc, WithBot.coe_add, ← add_assoc]
  refine (h.generate z x (leg y A) v C).trans (add_le_add_left ?_ _)
  refine (h.move w z (leg y A) v).trans (add_le_add_left ?_ _)
  exact h.generate w y A t (fun u b j => C j b u)

lemma route_bounds (z x y : X) {d r c : ℝ} (hr : 0 ≤ r)
    (hx : p.gap τ z x = (1-r)*d) (hy : p.gap τ z y = r*d)
    (A : Format X α) (C : I → R → U → ℤ)
    (hU : Nonempty U → d * dim U ≤ d * dim R + c)
    (t : I × α → K) :
    p.eval (leg z (leg x (leg y A))) (route C t) ≤
      p.eval (leg z A) t + ↑(d * dim R) ∧
    p.eval (leg z (leg x (leg y A))) (route C t) ≤
      p.eval (leg y A) t + ↑(d * dim R + r*c) := by
  constructor
  · refine (h.route_le z x y z A C t).trans (add_le_add_right (WithBot.coe_le_coe.mpr ?_) _)
    rw [hy, h.same, hx]
    exact le_of_eq (by ring)
  · rcases isEmpty_or_nonempty U with hu | hu
    · rw [h.bot_iff.mpr (by ext; simp [route] : route C t = 0)]
      exact bot_le
    refine (h.route_le z x y y A C t).trans (add_le_add_right (WithBot.coe_le_coe.mpr ?_) _)
    rw [h.same, h.symm, hy, hx]
    linarith [mul_le_mul_of_nonneg_left (hU hu) hr]

omit h [Finite α] [Fintype R] in
lemma route_apply (C : I → R → U → ℤ) (t : I × α → K) (i a b l) :
    route C t (i,a,b,l) = ∑ j, ((∑ u, C i a u * C j b u : ℤ) : K) * t (j,l) := by
  unfold route
  simp only [Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

variable {d c : ℝ}

open Classical in
omit h [Finite α] in
lemma route_split (s : Split I d c) (t : I × α → K) (i a b l) :
    (route s.C t + swap (route s.D t)) (i,a,b,l) = if a = b then t (i,l) else 0 := by
  rw [Pi.add_apply, swap, route_apply, route_apply, ← Finset.sum_add_distrib]
  dsimp only
  have sw (j) : ∑ m, s.D i b m * s.D j a m = ∑ m, s.D j a m * s.D i b m := by
    simp [mul_comm]
  simp_rw [sw, ← add_mul, ← Int.cast_add, s.identity]
  by_cases hab : a = b <;> simp [hab, apply_ite, ite_mul]

lemma route_cost (s : Split I d c) (z x y : X) (A : Format X α) (t : I × α → K) :
    p.eval (leg z (leg x (leg y A))) (route s.C t + swap (route s.D t)) =
      p.eval (leg z A) t + ↑(p.gap τ x y * dim s.R) := by
  classical
  rw [← h.wire, ← h.prod]
  symm
  refine p.eval_pad (fun b => (b.1.1, b.2, b.2, b.1.2)) ?_ ?_ ?_
  · intros
    simp [leg, or_imp]
    exact by tauto
  · intro b
    rw [route_split]
    simp
  · rintro ⟨i,a,b,l⟩ hv
    rw [route_split, ite_eq_right]
    rintro rfl
    exact hv ⟨((i,l),a),rfl⟩

end Rules

end OAI.NumberTheory.Langlands.Tensor.Placement
