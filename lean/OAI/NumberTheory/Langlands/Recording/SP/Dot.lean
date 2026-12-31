module

public import OAI.NumberTheory.Langlands.Recording.SP.Edge
import OAI.NumberTheory.Langlands.Score.WidthBounds
import OAI.NumberTheory.Langlands.Score.Bounds

/-!
# Dot charges detect width
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace Recording

open Equiv bipro
open scoped Ac

namespace SP

open Probability.Langlands
open scoped BigOperators
universe u

open Score Finset

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

private def dp (x y : Bool) : ℝ := if x=y then 3/2 else 1/8

private theorem dp_pos (x y : Bool) : 0 < dp x y := by unfold dp; split <;> norm_num

private def prodDp (i j : I) (s : Finset (Fin n)) (y : I × Fin n → Bool) : ℝ :=
  ∏ k ∈ s, dp (y (i,k)) (y (j,k))

private theorem prodDp_avg (i j : I) (h : i ≠ j) (s : Finset (Fin n)) :
    (𝔼 y, prodDp i j s y) = (13/16) ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp [prodDp]
  | @insert k s hk ih =>
    let negB : Perm Bool := ⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩
    let e := Equiv.piCongrRight (fun a => if (i,k) = a then negB else Equiv.refl _)
    let f := prodDp i j (insert k s)
    have hp y : prodDp i j s (e y) = prodDp i j s y := by
      apply prod_congr rfl
      intro l hl
      have ne : k ≠ l := by rintro rfl; contradiction
      simp [e,ne]
    have add y : f (e y) + f y = 13/8 * prodDp i j s y := by
      have fs z : f z = dp (z (i,k)) (z (j,k)) * prodDp i j s z := prod_insert hk
      rw [fs,fs,hp, ← add_mul]
      congr 1
      have da (x y : Bool) : dp (!x) y + dp x y = 13/8 := by
        cases x <;> cases y <;> norm_num [dp]
      simp [e,h,negB,da]
    have avg := expect_congr (s:=univ) rfl (fun y _ => add y)
    rw [expect_add_distrib, Fintype.expect_equiv e _ f (fun _ => rfl),
      ← Finset.mul_expect, ih] at avg
    rw [card_insert_of_notMem hk,pow_succ]
    change (𝔼 y, f y) = _
    linarith only [avg]

private def risk (y : I × Fin n → Bool) : ℝ :=
  ∑ i, ∑ j, if i=j then 0 else prodDp i j univ y

omit [Fintype I] in
private theorem risk_term_nonneg (y : I × Fin n → Bool) (i j : I) :
    0 ≤ if i=j then 0 else prodDp i j univ y := by
  split
  · exact le_rfl
  · exact prod_nonneg (fun k _ => (dp_pos ..).le)

private theorem risk_nonneg (y : I × Fin n → Bool) : 0 ≤ risk y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => risk_term_nonneg ..

private theorem diff_sq {y : I × Fin n → Bool} (h : risk y < 1)
    {i j : I} (ne : i ≠ j) :
    (n:ℝ)/2 ≤ ∑ k, (bipolar (y (i,k)) - bipolar (y (j,k)))^2 := by
  let p k := y (i,k) = y (j,k)
  let a := #{k | p k}
  let d := #{k | ¬p k}
  have ad : a+d=n := (card_filter_add_card_filter_not p).trans (by simp)
  have short : (3/2:ℝ)^a * (1/8)^d < 1 := by
    apply lt_of_le_of_lt _ h
    apply le_trans _ (single_le_sum (fun i _ => sum_nonneg fun j _ => risk_term_nonneg y i j)
      (mem_univ i))
    apply le_trans _ (single_le_sum (fun j _ => risk_term_nonneg y i j) (mem_univ j))
    rw [ite_eq_right ne,prodDp]
    unfold dp
    rw [prod_ite,prod_const,prod_const]
  have long : n ≤ 8*d := by
    by_contra! ha
    apply short.not_ge
    calc
      _ ≤ ((3/2:ℝ)^7 * (1/8))^d := one_le_pow₀ (by norm_num)
      _ ≤ _ := by
        rw [mul_pow, ← pow_mul]
        gcongr
        · norm_num
        · omega
  calc
    _ ≤ (d:ℝ) * 4 := by
      have e : (n:ℝ) ≤ 8*(d:ℝ) := by exact_mod_cast long
      linarith
    _ = _ := by
      rw [show (d:ℝ) = _ from (sum_boole _ _).symm,sum_mul]
      refine sum_congr rfl fun k _ => ?_
      unfold p
      cases y (i,k) <;> cases y (j,k) <;> norm_num

private theorem risk_avg {b : ℕ} (hb : 0 < b) (hn : 1000*b ≤ n)
    (hi : Fintype.card I = 2 ^ (8*b+1)) :
    (𝔼 y : I × Fin n → Bool, risk y) ≤ 1/2 := by
  let m := (8*b+1)+(8*b+1)
  calc
    _ ≤ ∑ _ : I, ∑ _ : I, (13/16:ℝ)^n := by
      simp_rw [risk,expect_sum_comm]
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      split
      · rw [Fintype.expect_const]; positivity
      · rename_i ne
        simp [prodDp_avg _ _ ne]
    _ = 2^m * (13/16:ℝ)^n := by simp [hi,m,pow_add,mul_assoc]
    _ ≤ 2^m * (1/2)^(m+1) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ (13/16:ℝ)^(4*(m+1)) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold m; omega)
        _ ≤ _ := by
          rw [pow_mul]
          exact pow_le_pow_left₀ (by positivity) (by norm_num) _
    _ = _ := by rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num

variable {S : Type} [Fintype S] (p : S → Perm I)

private def col (y : I × Fin n → Bool) (s : S) (a : I × Fin n) : ℝ :=
  bipolar (y (p s a.1,a.2)) / √((Fintype.card I : ℝ) * n)

section

omit [Fintype S]

variable (hi : 0 < (Fintype.card I : ℝ)) (hn : (0:ℝ) < n)
include hi hn

omit [DecidableEq I] in
private theorem row_col (y : I × Fin n → Bool) (s : S) :
    rowSq (col p y) s ≤ 1 := by
  have pos := mul_pos hi hn
  simp only [rowSq,col,div_pow,bipolar_sq,Real.sq_sqrt pos.le,sum_const,card_univ,
    Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
  rw [mul_one_div_cancel pos.ne']

private theorem var_col {y : I × Fin n → Bool} (hy : risk y < 1)
    (s t : S) :
    vario (edge p univ) s t ≤ 16 * vario (col p y) s t := by
  rw [edge_vario,count, ← sum_boole,sum_mul,vario,Fintype.sum_prod_type, mul_sum]
  refine sum_le_sum fun i _ => ?_
  simp only [col, ← sub_div,div_pow,Real.sq_sqrt (mul_pos hi hn).le, ← sum_div]
  split
  · rename_i ne
    field_simp
    linarith only [diff_sq hy ne,hn]
  · rename_i h; simp [not_ne_iff.mp h]

end

variable {C : Ac.{u}} [Abel C] [Measured C] [LengthComplete C]
  {X : S → C} {F : Score (Sb (bipro X))}

theorem dot_width {b : ℕ} (hb : 0 < b) (hn : 1000*b ≤ n)
    (hi : Fintype.card I = 2 ^ (8*b+1))
    {ε δ} (hd : 0 ≤ δ) (T : Transfer.{u} ε δ)
    (hf : F.InRange (-1) 1) (h : ε ≤ F.raWidth (edge p univ)) :
    δ / 2 ≤ 𝔼 y, 𝔼 x : I × Fin n → Bool, F.width (dotCharge p x y) := by
  have hi' : 0 < (Fintype.card I : ℝ) := by rw [hi]; positivity
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have e (y x : I × Fin n → Bool) : dotCharge p x y = raCharge (col p y) x := by
    funext s
    simp [dotCharge,raCharge,col,Fintype.sum_prod_type,mul_div_assoc,sum_div]
  simp_rw [e]
  calc
    _ ≤ 𝔼 y : I × Fin n → Bool, (δ - δ * risk y) := by
      rw [expect_sub_distrib,Fintype.expect_const, ← Finset.mul_expect]
      nlinarith [risk_avg hb hn hi]
    _ ≤ _ := by
      refine expect_le_expect fun y _ => ?_
      rcases lt_or_ge (risk y) 1 with hy|hy
      · exact (sub_le_self _ (mul_nonneg hd (risk_nonneg y))).trans
          (T hf _ _ (row_col p hi' hn' y) (var_col p hi' hn' hy) h)
      · apply le_trans (by nlinarith : δ - δ * risk y ≤ 0)
        exact expect_nonneg fun _ _ => width_nonneg (Bounded.l2 ⟨_,_,hf⟩) _

end OAI.NumberTheory.Langlands.Recording.SP
