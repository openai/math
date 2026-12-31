module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# An exponential determinant

Two analytic facts for the six-exponentials argument (lines 6227–6270).
For distinct real `xᵢ` and distinct real `yⱼ`:
* `det_ne`: nonvanishing of `det exp(xᵢ yⱼ)`, via Rolle.
* `det_bound`: an upper bound, using cancellation to save `exp(-n(n-1)/2)` compared to the
  trivial bound on a larger polydisk. Instead of Taylor series truncation, use the vanishing
  whenever `yⱼ` coincide. As each `yⱼ` is brought into the small disk we save a factor `exp(-1)`
  per other `y` variable already in that disk.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Six

open Real Finset Function

theorem exp_zeroes {n : ℕ} {x y c : Fin n → ℝ} (hx : Injective x) (hy : StrictMono y)
    (h : ∀ j, ∑ i, c i * exp (x i * y j) = 0) : ∀ i, c i = 0 := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    let z (i : Fin n) := x i.succ - x 0
    let f (t : ℝ) := c 0 + ∑ i, c i.succ * exp (z i * t)
    let g (t : ℝ) := ∑ i, (c i.succ * z i) * exp (z i * t)
    have hf (j) : f (y j) = 0 := by
      simpa [f, z, Fin.sum_univ_succ] using
        (show ∑ i, c i * exp ((x i - x 0) * y j) = 0 from by
          simp only [sub_mul, exp_sub, ← mul_div_assoc, ← sum_div, h, zero_div])
    have hg (t) : HasDerivAt f (g t) t := by
      unfold f g
      apply HasDerivAt.const_add
      apply HasDerivAt.fun_sum
      intro i _
      rw [mul_assoc, mul_comm (z i)]
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (z i)).exp.const_mul (c i.succ)
    have rol (i : Fin n) : ∃ t ∈ Set.Ioo (y i.castSucc) (y i.succ), g t = 0 :=
      exists_hasDerivAt_eq_zero (hy Fin.castSucc_lt_succ)
        (fun t _ => (hg t).continuousAt.continuousWithinAt)
        ((hf _).trans (hf _).symm) (fun t _ => hg t)
    choose t ht ht' using rol
    have htm : StrictMono t :=
      fun i j hij =>
        (ht i).2.trans_le ((hy.monotone (show i.succ ≤ j.castSucc from hij)).trans (ht j).1.le)
    have hz : Injective z :=
      fun _ _ he => Fin.succ_injective _ (hx (sub_left_inj.mp he))
    have hc (i : Fin n) : c i.succ = 0 := by
      have h0 : c i.succ * z i = 0 := ih hz htm ht' i
      exact (mul_eq_zero.mp h0).resolve_right <| sub_ne_zero.mpr <| hx.ne i.succ_ne_zero
    exact Fin.cases (by simpa [f, hc] using hf 0) hc

variable {n : ℕ}

public theorem det_ne {x y : Fin n → ℝ} (hx : Injective x) (hy : Injective y) :
    (Matrix.of fun i j => Complex.exp (x i * (y j : ℂ))).det ≠ 0 := by
  let A := Matrix.of fun i j => exp (x i * y j)
  suffices ha : A.det ≠ 0 by
    have he : (Matrix.of fun i j => Complex.exp (x i * (y j : ℂ))) =
        (Complex.ofRealHom.mapMatrix A) := by ext; simp [A]
    rw [he, ← RingHom.map_det]
    exact (map_ne_zero _).mpr ha
  intro h
  obtain ⟨c, hc, hc'⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
  let s := univ.image y
  have hs : #s = n := by simp [s, card_image_of_injective _ hy]
  apply hc
  exact funext (exp_zeroes hx (s.orderEmbOfFin hs).strictMono fun j => by
    obtain ⟨i, _, hi⟩ := mem_image.mp (s.orderEmbOfFin_mem hs j)
    rw [← hi]
    exact congrFun hc' i)

public theorem crude_det {A : Matrix (Fin n) (Fin n) ℂ} {B C : ℝ}
    (hn : n ≤ exp C) (h : ∀ i j, ‖A i j‖ ≤ exp B) :
    ‖A.det‖ ≤ exp (n * (B + C)) := by
  have hm : ‖A.det‖ ≤ n.factorial • exp B ^ n := by
    simpa only [Fintype.card_fin] using! Matrix.det_le
      (A := A) (abv := NormedField.toAbsoluteValue ℂ) (x := exp B) h
  refine hm.trans ?_
  rw [nsmul_eq_mul, mul_comm, mul_add, exp_add, exp_nat_mul, exp_nat_mul]
  gcongr
  exact le_trans (by exact_mod_cast Nat.factorial_le_pow n)
    (pow_le_pow_left₀ (by positivity) hn _)

open Metric

/-- A disk zero bound at fixed shrink ratio. -/
lemma disk {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hb : ∀ z, ‖z‖ = 10 * R → ‖f z‖ ≤ M)
    (s : Finset ℂ) (hs : ∀ z ∈ s, ‖z‖ ≤ R ∧ f z = 0)
    {w : ℂ} (hw : ‖w‖ ≤ R) :
    ‖f w‖ ≤ M * exp (-#s) := by
  induction s using Finset.induction_on generalizing M f with
  | empty =>
    simp only [card_empty, Nat.cast_zero, neg_zero, exp_zero, mul_one]
    apply Complex.norm_le_of_forall_mem_frontier_norm_le
      (U := closedBall 0 (10 * R)) isBounded_closedBall hf.diffContOnCl
    · simpa [frontier_closedBall _ (by positivity : 10 * R ≠ 0), mem_sphere] using hb
    · exact subset_closure (by simpa using hw.trans (by linarith : R ≤ 10 * R))
  | @insert a s ha ih =>
    obtain ⟨ha', ha0⟩ := hs a (mem_insert_self _ _)
    let g := dslope f a
    have eq (z) : ‖z - a‖ * ‖g z‖ = ‖f z‖ := by
      rw [← norm_smul, sub_smul_dslope_of_zero ha0]
    have gd : Differentiable ℂ g := differentiableOn_univ.mp <|
      (Complex.differentiableOn_dslope Filter.univ_mem).mpr hf.differentiableOn
    have gb (z) (hz : ‖z‖ = 10 * R) : ‖g z‖ ≤ M / (9 * R) := by
      rw [le_div_iff₀' (by positivity : 0 < 9 * R)]
      refine le_trans ?_ (hb z hz)
      rw [← eq]
      gcongr
      linarith [norm_sub_norm_le z a]
    have gs (z) (hz : z ∈ s) : ‖z‖ ≤ R ∧ g z = 0 := by
      obtain ⟨hz', hz0⟩ := hs z (mem_insert_of_mem hz)
      refine ⟨hz', ?_⟩
      simpa [hz0, sub_eq_zero, ne_of_mem_of_not_mem hz ha] using eq z
    rw [← eq, card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, neg_add, exp_add]
    calc
      _ ≤ (2 * R) * (M / (9 * R) * exp (-#s)) := by
        gcongr
        · linarith [norm_sub_le w a]
        · exact ih (by positivity) gd gb gs
      _ = M * (exp (-#s) * (2 / 9)) := by field_simp
      _ ≤ _ := by
        gcongr
        rw [exp_neg, le_inv_comm₀ (by norm_num) (by positivity)]
        linarith [exp_one_lt_three]

/-- The analytic upper bound. -/
public theorem det_bound {x y : Fin n → ℂ} {R B C : ℝ}
    (hR : 0 < R) (hn : n ≤ exp C) (hB : ∀ i, ‖x i‖ * (10 * R) ≤ B)
    (hy : Injective y) (hy' : ∀ j, ‖y j‖ ≤ R) :
    ‖(Matrix.of fun i j => Complex.exp (x i * y j)).det‖ ≤
      exp (n * (B + C) - n * (n - 1 : ℝ) / 2) := by
  let D (u : Fin n → ℂ) := (Matrix.of fun i j => Complex.exp (x i * u j)).det
  let M (k : ℝ) := exp (n * (B + C) - k * (k - 1) / 2)
  suffices aux : ∀ s : Finset (Fin n), ∀ u : Fin n → ℂ, (∀ j ∈ s, u j = y j) →
      (∀ j, ‖u j‖ ≤ 10 * R) → ‖D u‖ ≤ M (#s) by
    simpa only [card_univ, Fintype.card_fin] using
      aux univ y (by simp) (fun j => (hy' j).trans (by linarith))
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro u _ hu
    simp only [M, card_empty, Nat.cast_zero, zero_mul, zero_div, sub_zero]
    refine crude_det hn ?_
    intro i j
    rw [Matrix.of_apply, Complex.norm_exp, exp_le_exp]
    refine (Complex.re_le_norm _).trans (le_trans ?_ (hB i))
    rw [norm_mul]
    gcongr
    exact hu j
  | @insert a s ha ih =>
    intro u he hu
    let f (z : ℂ) := D (update u a z)
    have hd : Differentiable ℂ f := by
      simp only [f, D, Matrix.det_apply', Matrix.of_apply]
      have hu' (j) : Differentiable ℂ (fun z => update u a z j) := by
        by_cases h : j = a <;> simp [h]
      fun_prop
    have he' (z) (j) (hj : j ∈ s) : update u a z j = y j := by
      rw [update_of_ne (ne_of_mem_of_not_mem hj ha), he j (mem_insert_of_mem hj)]
    have hb (z) (hz : ‖z‖ = 10 * R) : ‖f z‖ ≤ M (#s) := by
      refine ih _ (he' z) fun j => ?_
      by_cases hj : j = a <;> simp [hj, hz, hu]
    have hs (z) (hz : z ∈ s.image y) : ‖z‖ ≤ R ∧ f z = 0 := by
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hz
      refine ⟨hy' j, Matrix.det_zero_of_column_eq (ne_of_mem_of_not_mem hj ha) fun k => ?_⟩
      rw [Matrix.of_apply, Matrix.of_apply, he' _ j hj, update_self]
    have hw : ‖u a‖ ≤ R := by rw [he a (mem_insert_self _ _)]; exact hy' _
    have hb' := disk hR (exp_pos _).le hd hb _ hs hw
    have ew : f (u a) = D u := by simp [f]
    rw [ew, card_image_of_injective _ hy] at hb'
    refine hb'.trans (le_of_eq ?_)
    unfold M
    rw [← exp_add, card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    congr 1
    ring

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Six
