module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Warm polarization

To remove a spectator after projecting out the extra worker leaves
(compare the replica descent after P4 §51). `fresh x y` measures a gap of x
over y after taking *fresh* copies of each. We use meet/join only between
fresh copies. The output simultaneously retains all deep individual tests.
-/


noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point

public structure Polar (X : Type*) where
  size : X → ℝ
  fresh : X → X → ℝ
  join : X → X → X
  meet : X → X → X
  mild : ∃ M, ∀ x, size x ∈ Set.Icc 0 M
  nonneg (x y) : 0 ≤ fresh x y
  left (x y) : size (join x y) = size y + fresh x y
  right (x y) : size (join x y) = size x + fresh y x
  add (x y) : size (join x y) + size (meet x y) = size x + size y

namespace Polar
variable {X : Type*} (P : Polar X)

public structure Tester (f : X → ℝ) : Prop where
  nonneg (x) : 0 ≤ f x
  mono (x y) : f y ≤ f x + P.fresh x y
  subm (x y) : f (P.join x y) + f (P.meet x y) ≤ f x + f y

open Finset
open scoped BigOperators


structure Fair (start : X) {I : Type} [Fintype I] (x : I → X) : Prop where
  size : (𝔼 i, P.size (x i)) = P.size start
  keeps (f) : P.Tester f → (𝔼 i, f (x i)) ≤ f start

variable {start : X} {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

def energy (x : I → X) := 𝔼 i, P.size (x i) ^ 2
def gain (a b : X) := P.fresh a b * P.fresh b a

def mix (x y : I → X) : I × Bool → X
| (i, true) => P.join (x i) (y i)
| (i, false) => P.meet (x i) (y i)

omit [Nonempty I] [Nonempty J] in
private lemma pair (f : I × J → ℝ) : (𝔼 i, f i) = 𝔼 i, 𝔼 j, f (i,j) := by
  simpa using Finset.expect_product univ univ f

omit [Nonempty I] in
private lemma turn (x y : I → X) (f : X → ℝ) :
    2 * (𝔼 p, f (P.mix x y p)) = 𝔼 i,
      (f (P.join (x i) (y i)) + f (P.meet (x i) (y i))) := by
  rw [pair, mul_expect]
  refine expect_congr rfl fun i _ => ?_
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, Fintype.card_bool]
  simp only [mix]
  push_cast
  ring

omit [Nonempty I] in
lemma fair_mix {x y : I → X} (hx : P.Fair start x) (hy : P.Fair start y) :
    P.Fair start (P.mix x y) where
  size := by
    have i := P.turn x y P.size
    simp_rw [P.add,expect_add_distrib,hx.size,hy.size] at i
    linarith
  keeps f h := by
    have i := (P.turn x y f).trans_le (expect_le_expect fun _ _ => h.subm ..)
    rw [expect_add_distrib] at i
    linarith only [i,hx.keeps f h,hy.keeps f h]

omit [Nonempty I] in
lemma energy_mix (x y : I → X) :
    2 * P.energy (P.mix x y) =
    P.energy x + P.energy y + 2 * (𝔼 i, P.gain (x i) (y i)) := by
  unfold energy
  rw [P.turn x y (fun a => P.size a ^ 2),mul_expect, ← expect_add_distrib,← expect_add_distrib]
  refine expect_congr rfl fun i _ => ?_
  unfold gain
  rw [eq_sub_of_add_eq' (P.left (x i) (y i)).symm, eq_sub_of_add_eq' (P.right (x i) (y i)).symm,
    eq_sub_of_add_eq' (P.add ..)]
  ring

def pool (start : X) : Set ℝ :=
  {z | ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (x : I → X),
    P.Fair start x ∧ z = P.energy x}

lemma bdd (start : X) : BddAbove (P.pool start) := by
  obtain ⟨M,m⟩ := P.mild
  use M^2
  rintro _ ⟨I,f,n,x,_,rfl⟩
  exact (expect_le_expect fun i _ =>
    sq_le_sq' ((neg_nonpos.mpr ((m _).1.trans (m (x i)).2)).trans (m _).1) (m (x i)).2
    ).trans_eq (Fintype.expect_const _)

lemma exists_fair (start : X) {ε : ℝ} (h : 0 < ε) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (x : I → X),
    P.Fair start x ∧
      (𝔼 i, P.gain (x i) (x i)) ≤ ε ∧
      (𝔼 i, 𝔼 j, P.gain (x j) (x i)) ≤ ε := by
  let c := fun _ : Unit => start
  have e : (P.pool start).Nonempty :=
    ⟨_,Unit,inferInstance,inferInstance,c,⟨Fintype.expect_const _,fun _ _ => le_of_eq (Fintype.expect_const _)⟩,rfl⟩
  obtain ⟨_,⟨I,f,n,x,hx,rfl⟩,l⟩ := exists_lt_of_lt_csSup e (sub_lt_self _ h)
  have t {J : Type} [Fintype J] [Nonempty J] {u v : J → X}
      (hu : P.Fair start u) (hv : P.Fair start v)
      (eu : P.energy u = P.energy x) (ev : P.energy v = P.energy x) :
      (𝔼 j, P.gain (u j) (v j)) ≤ ε := by
    have g := P.fair_mix hu hv
    have s : P.energy (P.mix u v) ≤ sSup (P.pool start) :=
      le_csSup (P.bdd _) ⟨_,_,inferInstance,_,g,rfl⟩
    linarith only [s,P.energy_mix u v,eu,ev,l]
  refine ⟨I,f,n,x,hx,t hx hx rfl rfl,?_⟩
  let u (p : I × I) := x p.2
  let v (p : I × I) := x p.1
  have n : (𝔼 p, P.gain (u p) (v p)) ≤ ε := by
    apply t
    · exact ⟨by simpa [pair,u] using hx.size,fun g h => by simpa [pair,u] using hx.keeps g h⟩
    · exact ⟨by simpa [pair,v] using hx.size,fun g h => by simpa [pair,v] using hx.keeps g h⟩
    · simp [energy,u,pair]
    · simp [energy,v,pair]
  simpa [pair,u,v] using n

public theorem select (start : X) {c ε : ℝ} (pc : 0 < c) (sc : c < 1) (pe : 0 < ε) :
    ∃ y : X, (1-c) * P.size y ≤ P.size start ∧ P.fresh y y ≤ ε ∧
      ∀ f, P.Tester f → c/2 * f y ≤ f start + ε := by
  classical
  let δ := c/8 * ε^2
  obtain ⟨I,_,_,x,hx,g,k⟩ := P.exists_fair start (show 0 < δ by unfold δ; positivity)
  obtain ⟨M,m⟩ := P.mild
  let high := fun i => P.size start < (1-c)*P.size (x i)
  let p := fun i => if high i then (1:ℝ) else 0
  have rank : (𝔼 i, p i) ≤ 1-c := by
    by_contra! h
    obtain ⟨i,hi⟩ : ∃ i, high i := by
      by_contra! n
      simp [p,n] at h
      linarith
    have t : P.size start * (𝔼 i, p i) < (1-c) * (𝔼 i, P.size (x i)) := by
      rw [mul_expect,mul_expect]
      refine expect_lt_expect (fun j _ => ?_) ⟨i,mem_univ _,?_⟩
      · by_cases u : high j
        · simpa [p,u] using le_of_lt u
        simpa [p,u] using mul_nonneg (by linarith : 0 ≤ 1-c) (m (x j)).1
      · simp [p,hi]; exact hi
    rw [hx.size] at t
    linarith only [t,mul_le_mul_of_nonneg_left h.le (m start).1]
  let a := fun i => P.gain (x i) (x i)
  let b := fun i => 𝔼 j, P.gain (x j) (x i)
  have a0 i : 0 ≤ a i := mul_nonneg (P.nonneg ..) (P.nonneg ..)
  have b0 i : 0 ≤ b i := expect_nonneg fun _ _ => mul_nonneg (P.nonneg ..) (P.nonneg ..)
  let ok := fun i => ¬ high i ∧ a i + b i ≤ ε^2
  let q := fun i => if ok i then (1:ℝ) else 0
  have frac : c/2 ≤ 𝔼 i, q i := by
    have e := show (𝔼 i : I, ε^2) ≤ 𝔼 i, (ε^2 * p i + (a i+b i) + ε^2 * q i) from
      expect_le_expect fun i _ => by
        by_cases h : ok i
        · simp only [q,h,p,h.1,ite_true,ite_false,mul_one,mul_zero]
          linarith only [a0 i,b0 i]
        by_cases t : high i
        · simp only [q,h,p,t,ite_true,ite_false,mul_one,mul_zero]
          linarith only [a0 i,b0 i]
        simp only [q,h,p,t,ite_false,mul_zero,add_zero,zero_add]
        exact le_of_not_ge (fun w => h ⟨t,w⟩)
    rw [Fintype.expect_const,expect_add_distrib,expect_add_distrib,
      expect_add_distrib,← mul_expect,← mul_expect] at e
    apply le_of_mul_le_mul_left _ (show 0 < ε^2 by positivity)
    dsimp [a,b] at e
    unfold δ at g k
    linarith only [e,g,k,mul_le_mul_of_nonneg_left rank (sq_nonneg ε),
      show 0 < c*ε^2 by positivity]
  have ne : (univ.filter ok).Nonempty := by
    by_contra! t
    have h i (hi : ok i) : False := by
      have m := mem_filter.mpr ⟨mem_univ i,hi⟩
      rw [t] at m; simp at m
    simp [q, show ∀ i, ¬ok i from h] at frac
    linarith
  obtain ⟨i,hi,maxi⟩ := exists_max_image _ (fun i => P.size (x i)) ne
  obtain ⟨_,y,u⟩ := mem_filter.mp hi
  have row : b i ≤ ε^2 := by linarith only [u,a0 i]
  refine ⟨x i,le_of_not_gt y,?_,fun f h => ?_⟩
  · have : a i ≤ ε^2 := by linarith only [u,b0 i]
    exact le_of_sq_le_sq (by rw [sq]; exact this) pe.le
  have t : (𝔼 j, q j * (2*ε*f (x i))) ≤
      𝔼 j, (2*ε*f (x j) + P.gain (x j) (x i) + ε^2) := by
    apply expect_le_expect
    intro j _
    by_cases o : ok j
    · simp only [q,o,ite_true,one_mul]
      unfold gain
      have m := maxi j (mem_filter.mpr ⟨mem_univ j,o⟩)
      have e : P.fresh (x j) (x i) ≤ P.fresh (x i) (x j) := by
        linarith only [P.left (x j) (x i),P.right (x j) (x i),m]
      linarith only [mul_le_mul_of_nonneg_left (h.mono (x j) (x i)) pe.le,
        sq_nonneg (P.fresh (x j) (x i)-ε),
        mul_le_mul_of_nonneg_left e (P.nonneg (x j) (x i))]
    simp only [q,o,ite_false,zero_mul]
    exact add_nonneg (add_nonneg (mul_nonneg (by positivity) (h.nonneg _))
      (mul_nonneg (P.nonneg ..) (P.nonneg ..))) (by positivity)
  rw [← expect_mul,expect_add_distrib,expect_add_distrib,Fintype.expect_const,← mul_expect] at t
  apply le_of_mul_le_mul_left _ pe
  unfold b at row
  linarith only [t,row,mul_le_mul_of_nonneg_left (hx.keeps f h) pe.le,
    mul_le_mul_of_nonneg_right frac (mul_nonneg pe.le (h.nonneg (x i)))]
