module

public import OAI.NumberTheory.Langlands.Tensor.HeightProof.Menu

/-!
# From a binary decomposition to a menu

Raise to powers grouping by letter counts to get a short list.
-/

public section

namespace OAI.NumberTheory.Langlands.Tensor.HeightProof

open _root_.NumberField
open scoped Classical


open Finset

private noncomputable def hist {n} (w : Fin n → Bool) (i : Bool) : Fin (n+1) :=
  ⟨#{j | w j = i}, Nat.lt_succ_of_le ((card_le_univ _).trans (by simp))⟩

private theorem hist_eq {n} (w : Fin n → Bool) (a : Bool → ℝ) :
    ∑ j, a (w j) = ∑ i, (hist w i).val * a i := by
  simp only [hist, ← nsmul_eq_mul, ← sum_const, sum_filter]
  rw [sum_comm]; simp

private theorem log_le {k n : ℕ} (h : k ≤ 2^n) : Real.log k ≤ n := by
  obtain rfl | hk := k.eq_zero_or_pos
  · simp
  rw [Real.log_le_iff_le_exp (by positivity)]
  calc (k : ℝ) ≤ 2 ^ n := by exact_mod_cast h
    _ ≤ Real.exp 1 ^ n := pow_le_pow_left₀ (by norm_num)
      (by simpa [one_add_one_eq_two] using Real.add_one_le_exp 1) _
    _ = _ := by rw [← Real.exp_nat_mul, mul_one]

variable {X K α I : Type} [Field K] [NumberField K]
  {S : Stage K} {σ : I → Price X K} {l : ℝ}
  [Finite α] {F : Format X α} {t : α → K}

omit [NumberField K] in
private theorem word_price {p : Price X K} (hp : p.Law .trivial)
    {u : Bool → α → K} {a : Bool → ℝ} {b : ℝ}
    (h : ∀ i, p.eval F (u i) ≤ ↑(b - l * a i))
    (n : ℕ) (w : Fin n → Bool) :
    p.eval (F.pow n) (tpi (u ∘ w)) ≤ ↑(n*b - l * (∑ j, a (w j))) := by
  rw [Format.pow, hp.pi]
  refine (sum_le_sum fun j _ => h (w j)).trans ?_
  rw [← WithBot.coe_sum,sum_sub_distrib,← mul_sum]
  simp

private theorem bits_word (u : Side → Bool → α → K) :
    ∃ b : ℝ, ∀ n, ∃ d : K, d ≠ 0 ∧ ∀ s (w : Fin n → Bool) x,
      Modular.Bits (d * tpi (u s ∘ w) x) (b*n) := by
  let : Finite Side := by
    let f : Bool → Side := fun b => if b then .fin else .inf
    exact Finite.of_surjective f (by rintro (_|_); exact ⟨true,rfl⟩; exact ⟨false,rfl⟩)
  obtain ⟨b,h⟩ := power_palette (fun p : Side × Bool × α => u p.1 p.2.1 p.2.2)
  refine ⟨b,fun n => ?_⟩
  obtain ⟨d,hd,h'⟩ := h n
  refine ⟨d,hd,fun s w x => ?_⟩
  simpa [tpi,finprod_eq_prod_of_fintype] using h' (fun j => ⟨s,w j,x j⟩)

/-- Pay additionally the space-width and the tradeoff coefficient:
these bound losses from summation (log 2 ≤ 1). -/
theorem menu_binary
    (hσ : ∀ i, (σ i).Law .trivial)
    {r : Finset X} (hr : r.Nonempty) (ha : F.On r)
    (u : Side → Bool → α → K) (a : Side → Bool → ℝ)
    (eq : ∀ s, t = ∑ j, u s j)
    (hc : ∀ s j, Cost S s (u s j) (a s j))
    (b : I → ℝ)
    (hp : ∀ i s j, (σ i).eval F (u s j) ≤
      ↑(b i - (σ i).width .trivial r - l - l * a s j)) :
    Menu S σ l (Test.mk F t) b := by
  obtain ⟨B,bits⟩ := bits_word u
  refine ⟨_,inferInstance,_,_,rfl,2,1+B,fun n s => ?_⟩
  obtain ⟨d,hd,hbits⟩ := bits n
  let Wgt (w : Fin n → Bool) := tpi (u s ∘ w)
  let coeff (j : Bool → Fin (n+1)) := ∑ k, (j k).val * a s k
  let L (j : Bool → Fin (n+1)) := {w : Fin n → Bool // hist w = j}
  have card (j) : Fintype.card (L j) ≤ 2^n :=
    (Fintype.card_subtype_le _).trans (by simp)
  have c (j) (w : L j) : ∑ k, a s (w.1 k) = coeff j := by
    rw [hist_eq,w.2]
  refine ⟨_,inferInstance,
    (fun j => ∑ w : L j, Wgt w.1), (fun j => coeff j + n),
    by simp, ⟨d,hd,?_⟩, ?_, ?_, ?_⟩
  · intro j x
    simp only [Finset.sum_apply,mul_sum,add_mul,one_mul]
    exact Modular.Bits.sum_const (fun w _ => hbits s w.1 x)
      (by rw [card_univ,Real.rpow_natCast]; exact_mod_cast card j)
  · rw [eq s]
    refine Eq.trans ?_ (Fintype.sum_fiberwise hist Wgt).symm
    funext
    simp only [tpow,tpi,Wgt,Function.comp_apply,
      Finset.sum_apply,finprod_eq_prod_of_fintype,Fintype.prod_sum]
  · intro j
    refine (Cost.sum (a := coeff j) (fun w : L j => ?_)).mono
      (add_le_add le_rfl (log_le (card j)))
    rw [← c j w]
    exact Cost.pi (fun k => hc s (w.1 k))
  · intro i j
    have hon : (F.pow n).On r := fun _ hx _ _ _ => ha hx _ _
    let width := (σ i).width .trivial r
    have step (w : L j) :
        (σ i).eval (F.pow n) (Wgt w.1) ≤
          ↑(n * (b i - width - l) - l * coeff j) := by
      rw [← c j w]
      exact word_price (hσ i) (hp i s) n w.1
    refine (add_le_add (eval_sum (hσ i) hr hon step) le_rfl).trans ?_
    rw [← WithBot.coe_add,WithBot.coe_le_coe]
    have := mul_le_mul_of_nonneg_left (log_le (card j)) ((hσ i).width_nonneg r)
    unfold width
    linarith

end OAI.NumberTheory.Langlands.Tensor.HeightProof
