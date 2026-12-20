module

public import OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.WeakRing
public import Mathlib.RingTheory.Henselian
import Mathlib.Algebra.Polynomial.Inductions

/-!
# Weak completion is henselian

A short proof from the digit series calculus. The point is that in
solving `y = p * f(y)` the coefficient at digit n will have degree
at most n in the coefficients of f.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer

open Polynomial

namespace Fix

variable {A : Type*} [CommRing A]

/-- Operator evaluating the polynomial at a digit series. -/
structure Eval (f : A[X]) (t : Set A) (op : (ℕ → A) → (ℕ → A)) : Prop where
  digits {p : ℕ} {x : ℕ → A} {a : A} :
    HasDigits p x a → HasDigits p (op x) (f.eval a)
  congr {x y n} : (∀ i ≤ n, x i = y i) → op x n = op y n
  deg (S : Subring A) (s : Set A) (h : t ⊆ s) (n : ℕ) (x)
    (hx : ∀ i ≤ n, Deg S s i (x i)) :
    Deg S s (n+1) (op x n)

lemma exists_eval (f : A[X]) :
    ∃ t : Set A, t.Finite ∧ ∃ op, Eval f t op := by
  induction f using Polynomial.induction_on with
  | C a =>
    refine ⟨_, Set.finite_singleton a, fun _ => Digits.pure a,
      ?_, fun _ => rfl, fun S s h n _ _ => ?_⟩
    · intro p x b _
      rw [eval_C]
      exact HasDigits.pure p a
    · exact (Digits.pure_deg (.var (h (Set.mem_singleton _))) n).mono (by omega)
  | add f g ih jh =>
    obtain ⟨t,ft,p,hp⟩ := ih
    obtain ⟨u,fu,q,hq⟩ := jh
    refine ⟨_,ft.union fu,fun x n => p x n + q x n, ?_,
      fun e => congrArg₂ (· + ·) (hp.congr e) (hq.congr e),
      fun S s h n x hx =>
        .add (hp.deg S s (Set.subset_union_left.trans h) n x hx)
          (hq.deg S s (Set.subset_union_right.trans h) n x hx)⟩
    intro _ _ _ e
    rw [eval_add]
    exact (hp.digits e).add (hq.digits e)
  | monomial m a ih =>
    obtain ⟨t,ft,p,hp⟩ := ih
    rw [pow_succ, ← mul_assoc]
    refine ⟨t,ft,fun x => Digits.conv (p x) x, ?_, ?_, ?_⟩
    · intro _ _ _ e
      rw [eval_mul, eval_X]
      exact (hp.digits e).mul e
    · intro x y n e
      unfold Digits.conv Digits.diagonal
      refine Finset.sum_congr rfl fun ij hij => ?_
      have := Finset.mem_antidiagonal.mp hij
      exact congrArg₂ (· * ·)
        (hp.congr (fun i h => e i (by omega))) (e _ (by omega))
    · intro S s h n x hx
      unfold Digits.conv Digits.diagonal
      refine Deg.sum fun ij hij => ?_
      have := Finset.mem_antidiagonal.mp hij
      exact ((hp.deg S s h ij.1 x (fun i e => hx i (by omega))).mul
        (hx ij.2 (by omega))).mono (by omega)

private def recDig (op : (ℕ → A) → (ℕ → A)) : ℕ → A
  | 0 => 0
  | n+1 => op (fun i => if _h : i ≤ n then recDig op i else 0) n

lemma digits_fix (S : Subring A) (f : A[X]) :
    ∃ x, Growth S x ∧ ∀ p b, HasDigits p x b → HasDigits p x ((p:A) * f.eval b) := by
  obtain ⟨t,ft,op,hop⟩ := exists_eval f
  let x := recDig op
  have x0 : x 0 = 0 := by rw [show x = recDig op from rfl, recDig]
  have xs (n) : x (n+1) = op x n := by
    change recDig op (n+1) = _
    rw [recDig]
    exact hop.congr fun i hi => dite_eq_left hi
  refine ⟨x,⟨_,ft,fun n => ?_⟩, fun p b d => ?_⟩
  · suffices Deg S t n (x n) from this.mono (Nat.le_succ _)
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => rw [x0]; exact .zero
      | succ n =>
        rw [xs]
        exact hop.deg _ _ le_rfl n x (fun i hi => ih i (Nat.lt_succ_of_le hi))
  · have e : HasDigits p (fun i => x (1+i)) (f.eval b) := by
      have eq := funext (fun i => (congrArg x (Nat.add_comm 1 i)).trans (xs i))
      rw [eq]
      exact hop.digits d
    simpa only [Digits.cut_succ, Digits.cut_zero, x0, mul_zero, zero_add, pow_one]
      using HasDigits.of_shift 1 e

private lemma lin_quad (f : A[X]) (a : A) :
    ∃ q : A[X], ∀ b : A,
      f.eval (b+a) = b * (b * q.eval b + f.derivative.eval a) + f.eval a := by
  refine ⟨(taylor a f).divX.divX, fun b => ?_⟩
  have e := X_mul_divX_add (taylor a f)
  rw [← (taylor a f).divX.X_mul_divX_add, coeff_divX,
    taylor_coeff_one, taylor_coeff_zero] at e
  simpa only [taylor_eval, eval_add, eval_mul, eval_X, eval_C] using congrArg (eval b) e.symm

end Fix

variable {A : Type*} [CommRing A] {p : ℕ} {S : Subring A}

theorem WeaklyComplete.fix (h : WeaklyComplete p S) (f : A[X]) :
    ∃ y, y = (p:A) * f.eval y := by
  have := h.hausdorff
  obtain ⟨x,hx,fx⟩ := Fix.digits_fix S f
  obtain ⟨y,hy⟩ := h.exists_sum hx
  exact ⟨y,hy.unique (fx _ _ hy)⟩

theorem WeaklyComplete.root (h : WeaklyComplete p S) (f : A[X]) (a : A)
    (ha : (p:A) ∣ f.eval a) (hd : IsUnit (f.derivative.eval a)) :
    ∃ r, f.IsRoot r ∧ (p:A) ∣ r - a := by
  obtain ⟨e,he⟩ := ha
  obtain ⟨v,hv⟩ := hd.exists_right_inv
  let c := -(v * e)
  obtain ⟨q,Q⟩ := Fix.lin_quad f a
  obtain ⟨y,hy⟩ := h.fix (C (-v) * (C c + X)^2 *
    q.comp (C (p:A) * (C c + X)))
  simp only [eval_mul, eval_C, eval_add, eval_X, eval_pow, eval_comp] at hy
  refine ⟨(p:A) * (c+y) + a, ?_, by rw [add_sub_cancel_right]; exact dvd_mul_right ..⟩
  rw [Polynomial.IsRoot, Q, he]
  let d := f.derivative.eval a
  let z := q.eval ((p:A) * (c+y))
  change (p:A) * (c+y) * ((p:A) * (c+y) * z + d) + (p:A) * e = 0
  calc
    _ = (p:A) * (c*d + e + (y*d + (p:A) * (c+y)^2 * z)) := by ring
    _ = (p:A) * (0 + 0) := by
      have a₁ : c*d + e = 0 := by
        dsimp [c, d]
        rw [neg_mul, mul_right_comm, mul_comm v, hv, one_mul, neg_add_cancel]
      have a₂ : y*d = -((p:A)*(c+y)^2*z) := calc
        _ = (p:A) * (-v * (c+y)^2 * z) * d := congrArg (· * d) hy
        _ = - ((p:A) * (c+y)^2 * z) * (f.derivative.eval a * v) := by dsimp [d]; ring
        _ = _ := by rw [hv, mul_one]
      rw [a₁,a₂,neg_add_cancel]
    _ = 0 := by rw [add_zero, mul_zero]

lemma WeaklyComplete.powerIdeal_le_jacobson (h : WeaklyComplete p S) :
    powerIdeal p A ≤ (⊥ : Ideal A).jacobson :=
  (Ideal.span_singleton_le_iff_mem _).mpr h.mem_jacobson

theorem WeaklyComplete.henselian (h : WeaklyComplete p S) :
    HenselianRing A (powerIdeal p A) where
  jac := h.powerIdeal_le_jacobson
  is_henselian f _ a ha hd := by
    have := isLocalHom_of_le_jacobson_bot _ h.powerIdeal_le_jacobson
    obtain ⟨y,r,e⟩ := h.root f a (Ideal.mem_span_singleton.mp ha)
      (IsUnit.of_map (Ideal.Quotient.mk (powerIdeal p A)) _ hd)
    exact ⟨y,r,Ideal.mem_span_singleton.mpr e⟩

theorem Weak.henselian (p : ℕ) (S : Subring A) :
    HenselianRing (Weak p S) (powerIdeal p (Weak p S)) :=
  (Weak.weaklyComplete p S).henselian

end OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer
