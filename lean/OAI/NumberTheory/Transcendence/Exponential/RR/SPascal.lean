module

public import OAI.NumberTheory.Transcendence.Exponential.RR.SProgram
import OAI.NumberTheory.Transcendence.Shared.TateJet
import OAI.NumberTheory.Transcendence.MatrixApprox.Tensor

/-!
# Changing both arguments of a tail matrix

Truncated Taylor translation to high precision at a finite place, using
Pascal's identity. Companion to TateJet.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.RR.S

open Matrix MatrixApprox PowerSeries
open Real (exp)
open scoped Kronecker

section

open Finset

variable {R : Type} [CommSemiring R]

private def step (δ : R) (i n : ℕ) : R :=
  (n.choose i : R) * δ^(n-i)

variable (δ : R)

private lemma step_zero (n : ℕ) : step δ 0 n = δ^n := by simp [step]

private lemma step_succ_zero (i : ℕ) : step δ (i+1) 0 = 0 := by simp [step]

private lemma step_succ (i n : ℕ) :
    step δ (i+1) (n+1) = step δ i n + step δ (i+1) n * δ := by
  simp only [step, Nat.choose_succ_succ, Nat.succ_sub_succ_eq_sub, Nat.cast_add, add_mul]
  by_cases h : i+1 ≤ n
  · rw [mul_assoc, ← pow_succ, show n-(i+1)+1=n-i by omega]
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < i+1)]
    simp

private lemma step_conv (i j n : ℕ) :
    ∑ x ∈ antidiagonal n, step δ i x.1 * step δ j x.2 = step δ (i+j+1) (n+1) := by
  induction n generalizing j with
  | zero =>
    rw [step_succ]
    cases j <;> simp [step_zero, step_succ_zero, ← Nat.add_assoc]
  | succ n ih =>
    rw [Finset.Nat.sum_antidiagonal_succ', step_succ]
    cases j with
    | zero =>
      simp only [step_zero, pow_zero, mul_one, pow_succ, add_zero, ← mul_assoc, ← sum_mul]
      simpa only [step_zero] using congrArg
        (fun t => step δ i (n+1) + t * δ) (ih 0)
    | succ j =>
      simp only [step_succ_zero, step_succ, mul_zero, zero_add, mul_add, ← mul_assoc,
        sum_add_distrib, ← sum_mul, ih, ← Nat.add_assoc]

private def triangle (N : ℕ) : Finset (ℕ × ℕ) :=
  (range N).biUnion antidiagonal

private lemma mem_triangle (N : ℕ) (p : ℕ × ℕ) :
    p ∈ triangle N ↔ p.1 + p.2 < N := by simp [triangle]

private lemma tri_sum (a : ℕ → R) (i j N : ℕ) :
    (∑ p ∈ triangle N, step δ i p.1 * a (p.1+p.2+1) * step δ j p.2) =
      ∑ n : Fin (N+1), step δ (i+j+1) n * a n := by
  rw [triangle, sum_biUnion,
    Fin.sum_univ_eq_sum_range (fun n => step δ (i+j+1) n * a n),
    sum_range_succ', step_succ_zero, zero_mul, add_zero]
  · refine sum_congr rfl (fun n _ => ?_)
    rw [← step_conv, sum_mul]
    refine sum_congr rfl (fun p hp => ?_)
    rw [mem_antidiagonal.mp hp, mul_right_comm]
  · intro n _ m _ h
    exact disjoint_left.mpr fun p hp hq =>
      h ((mem_antidiagonal.mp hp).symm.trans (mem_antidiagonal.mp hq))

end

def flipT {R : Type*} {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    Matrix (Fin n) (Fin m) R :=
  A.transpose.submatrix Fin.rev Fin.rev

lemma flipT_apply {R : Type*} {m n : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (i : Fin n) (j : Fin m) : flipT A i j = A j.rev i.rev := rfl

variable {k : Type} [NormedField k] [IsUltrametricDist k]
  {ε P : ℝ} {δ : k} {m n N : ℕ}

private lemma step_norm {t : ℝ} (h : ‖δ‖ ≤ exp (-t)) (i n : ℕ) :
    ‖step δ i n‖ ≤ exp (-t * (n-i : ℝ)) := by
  unfold step
  by_cases hi : i ≤ n
  · rw [norm_mul, norm_pow, mul_comm (-t), ← Nat.cast_sub hi, Real.exp_nat_mul]
    exact (mul_le_of_le_one_left (by positivity)
      (IsUltrametricDist.norm_natCast_le_one ..)).trans
        (pow_le_pow_left₀ (norm_nonneg _) h _)
  rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, norm_zero]
  positivity

lemma translate_ultra (h : ‖δ‖ ≤ 1) (m N : ℕ) : MatSmall 0 (translateMat m N δ) := by
  intro i j
  rw [translateMat_apply]
  change ‖step δ i j‖ ≤ _
  simpa using step_norm (t := 0) (by simpa using h) i j

open Finset

private lemma tail_norm (hε : 0 ≤ ε) (hδ : ‖δ‖ ≤ exp (-100*ε))
    {a : Tate k (exp (-ε))} (ha : ‖a‖ ≤ exp P)
    {i j : ℕ} (hij : 2*(i+j+1) ≤ N) (p : ℕ × ℕ) (hp : p ∉ triangle N) :
    ‖step δ i p.1 * coeff (p.1+p.2+1) (Tate.forget a) * step δ j p.2‖ ≤ exp (P - 40*ε*N) := by
  rw [neg_mul] at hδ
  rw [norm_mul, norm_mul]
  apply (mul_le_mul (mul_le_mul (step_norm hδ ..) (TateJet.coeff_le le_rfl ha _)
    (by positivity) (by positivity)) (step_norm hδ ..) (by positivity) (by positivity)).trans
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  push_cast
  rw [mem_triangle, not_lt] at hp
  have h : (N:ℝ) ≤ p.1 + (p.2:ℝ) := by exact_mod_cast hp
  have h' : 2*((i:ℝ)+j+1) ≤ N := by exact_mod_cast hij
  nlinarith

variable [CompleteSpace k] [Fact (0 < exp (-ε))]

private lemma pascal (hε : 0 ≤ ε) (hδ : ‖δ‖ ≤ exp (-100*ε)) (hd : ‖δ‖ ≤ exp (-ε))
    {a : Tate k (exp (-ε))} (ha : ‖a‖ ≤ exp P)
    {i j : ℕ} (hij : 2*(i+j+2) ≤ N) :
    ‖(∑ p ∈ (range N) ×ˢ (range N), step δ i p.1 *
        coeff (p.1+p.2+1) (Tate.forget a) * step δ j p.2) -
      coeff (i+j+1) (Tate.forget (Tate.translate hd a))‖ ≤ exp (P - 40*ε*N) := by
  have ht : triangle N ⊆ (range N) ×ˢ (range N) := by
    intro p hp
    rw [mem_triangle] at hp
    simp only [mem_product, mem_range]
    omega
  rw [← sum_sdiff ht, add_sub_assoc]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
  · exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_pos _).le
      (fun p hp => tail_norm hε hδ ha (by omega) p (mem_sdiff.mp hp).2)
  · rw [tri_sum δ (fun n => coeff n (Tate.forget a))]
    rw [neg_mul] at hδ
    have h := TateJet.error le_rfl (by positivity) (by linarith) hd hδ ha
      (by omega : i+j+2 ≤ N+1) (Fin.last (i+j+1))
    simp only [translateMat_apply, Fin.val_last] at h
    refine h.trans (Real.exp_le_exp.mpr ?_)
    push_cast
    have : 2*((i:ℝ)+j+2) ≤ N := by exact_mod_cast hij
    nlinarith

variable {V H : Type} [DecidableEq V] [DecidableEq H] [Fintype V] [Fintype H]

lemma translate_tail (hε : 0 ≤ ε) (hδ : ‖δ‖ ≤ exp (-100*ε)) (hd : ‖δ‖ ≤ exp (-ε))
    {A : Matrix V H (Tate k (exp (-ε)))} (hA : MatSmall P A) (hmn : 2*(m+n) ≤ N) :
    MatSmall (P - 40*ε*N)
      (dup V (translateMat m N δ) *
        tail N N (A.map Tate.forget) *
        dup H (flipT (translateMat n N δ)) -
        tail m n ((A.map (Tate.translate hd)).map Tate.forget)) := by
  rintro ⟨v,i⟩ ⟨h,j⟩
  have hp := pascal hε hδ hd (hA v h)
    (i := i) (j := j.rev) (N := N) (by omega)
  rw [sum_product, sum_comm] at hp
  rw [Matrix.sub_apply, mul_apply]
  simp only [dup, tail, mul_apply, Fintype.sum_prod_type_right, kroneckerMap_apply,
    one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, sum_ite_eq, sum_ite_eq', mem_univ, ite_true,
    of_apply, map_apply, flipT_apply]
  rw [← Equiv.sum_comp Fin.revPerm, show n+i.val-j.val = i.val + j.rev.val+1 by
    rw [Fin.val_rev]; omega]
  simp only [← Fin.sum_univ_eq_sum_range] at hp
  refine le_trans (le_of_eq ?_) hp
  congr 2
  apply sum_congr rfl
  intro x _
  rw [sum_mul]
  apply sum_congr rfl
  intro y _
  rw [translateMat_apply, translateMat_apply]
  rw [show Fin.revPerm x = x.rev by rfl, Fin.rev_rev]
  rw [show N+y.val-x.rev.val = y.val+x.val+1 by rw [Fin.val_rev]; omega]
  rfl

private def dual (M : Matrix (V × Fin m) (H × Fin n) k) :
    Matrix (H × Fin n) (V × Fin m) k :=
  M.transpose.submatrix (Prod.map id Fin.rev) (Prod.map id Fin.rev)


omit [IsUltrametricDist k] [CompleteSpace k] [DecidableEq V] [DecidableEq H] [Fintype V] in
private lemma dual_mul {U : Type} {ℓ : ℕ} (M : Matrix (V × Fin m) (H × Fin n) k)
    (T : Matrix (H × Fin n) (U × Fin ℓ) k) :
    dual (M * T) = dual T * dual M := by
  rw [dual, dual, dual, transpose_mul]
  exact (submatrix_mul_equiv _ _ _ (Equiv.prodCongr (.refl _) Fin.revPerm) _).symm

omit [IsUltrametricDist k] [CompleteSpace k] [DecidableEq V] [DecidableEq H] [Fintype V] [Fintype H] in
private lemma dual_jet (A : Matrix V H (PowerSeries k)) (m : ℕ) :
    dual (jetMat m A) = jetMat m A.transpose := by
  ext i j
  simp [dual, jetMat_apply, Fin.val_rev]
  rw [show m-(j.2.val+1) - (m-(i.2.val+1)) = i.2.val - j.2.val by omega]
  split_ifs <;> first | rfl | omega

omit [IsUltrametricDist k] [CompleteSpace k] [Fintype V] in
private lemma dual_dup (T : Matrix (Fin m) (Fin n) k) :
    dual (dup V T) = dup V (flipT T) := by
  ext
  simp [dual, dup, flipT_apply, one_apply, eq_comm]

lemma translate_dual (hε : 0 ≤ ε) (hδ : ‖δ‖ ≤ exp (-100*ε)) (hd : ‖δ‖ ≤ exp (-ε))
    {B : Matrix H V (Tate k (exp (-ε)))} (hB : MatSmall P B) (hn : 2*n ≤ N) :
    MatSmall (P - 40*ε*N)
      (jetMat N (B.map Tate.forget) * dup V (flipT (translateMat n N δ)) -
        dup H (flipT (translateMat n N δ)) *
          jetMat n ((B.map (Tate.translate hd)).map Tate.forget)) := by
  rw [neg_mul] at hδ
  have h' : MatSmall _ (dual
      (dup V (translateMat n N δ) * jetMat N (B.transpose.map Tate.forget)) -
    dual (jetMat n ((B.transpose.map (Tate.translate hd)).map Tate.forget) *
      dup H (translateMat n N δ))) :=
    fun i j =>
    TateJet.move le_rfl (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hε))
      (by linarith) hd hδ (show MatSmall P B.transpose from fun i j => hB j i) (by omega : n ≤ N) _ _
  rw [dual_mul, dual_mul, dual_dup, dual_dup, dual_jet, dual_jet] at h'
  have : 2*(n:ℝ) ≤ N := by exact_mod_cast hn
  exact h'.mono (by nlinarith)


omit [CompleteSpace k] [Fact (0 < exp (-ε))] [DecidableEq V] [DecidableEq H] [Fintype V] [Fintype H] in
private lemma tail_small (hε : 0 ≤ ε) {A : Matrix V H (Tate k (exp (-ε)))}
    (hA : MatSmall P A) (N : ℕ) :
    MatSmall (P + 2*ε*N) (tail N N (A.map Tate.forget)) := by
  rintro ⟨i,j⟩ ⟨h,t⟩
  apply (TateJet.coeff_le le_rfl (hA i h) _).trans
  have : ((N+j.val-t.val:ℕ):ℝ) ≤ 2 * N := by exact_mod_cast (by omega)
  rw [Real.exp_le_exp]
  nlinarith

/-- Move both arguments of a regular response before the change of frame. -/
lemma translate_rsp (hε : 0 ≤ ε) (hδ : ‖δ‖ ≤ exp (-100*ε)) (hd : ‖δ‖ ≤ exp (-ε))
    {A : Matrix V H (Tate k (exp (-ε)))} {B : Matrix H V (Tate k (exp (-ε)))}
    (hA : MatSmall P A) (hB : MatSmall P B) (hmn : 2*(m+n) ≤ N) :
    MatSmall (2*P - 38*ε*N)
      (dup V (translateMat m N δ) *
        (tail N N (A.map Tate.forget) * jetMat N (B.map Tate.forget)) *
        dup V (flipT (translateMat n N δ)) -
        tail m n ((A.map (Tate.translate hd)).map Tate.forget) *
          jetMat n ((B.map (Tate.translate hd)).map Tate.forget)) := by
  have hb : MatSmall P (B.map (Tate.translate hd)) :=
    fun _ _ => (Tate.norm_translate_le hd _).trans (hB _ _)
  have h1 := (translate_tail hε hδ hd hA hmn).mul_ultra (TateJet.small le_rfl hε hb n)
  have ht := translate_ultra
    (hd.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hε))) m N
  have h2 := ((dup_small V ht).mul_ultra (tail_small hε hA N)).mul_ultra
    (translate_dual hε hδ hd hB (by omega : 2*n ≤ N))
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc] at h1 h2 ⊢
  rw [← sub_add_sub_cancel (dup V _ * _) _ _]
  refine (h2.mono (by linarith)).add_ultra (h1.mono ?_)
  have : (n:ℝ) ≤ N := by exact_mod_cast (by omega)
  nlinarith

end OAI.NumberTheory.Transcendence.Exponential.RR.S
