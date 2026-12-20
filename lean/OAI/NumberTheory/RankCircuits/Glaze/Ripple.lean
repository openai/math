module
public import OAI.NumberTheory.RankCircuits.Glaze.Column

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Glaze

open Real

variable {I K : Type*} [Fintype I] [RCLike K]
variable {A B R : Matrix I I K} {u v ε δ : ℝ}

/-- Entrywise noise. -/
def Noise (u : ℝ) (A : Matrix I I K) : Prop := ∀ i j, ‖A i j‖ ≤ exp u

omit [Fintype I] in
lemma Noise.mono (a : Noise u A) (e : u ≤ v) : Noise v A :=
  fun i j => (a i j).trans (exp_le_exp.mpr e)

omit [Fintype I] in
lemma Noise.add (a : Noise u A) (b : Noise v B) : Noise (max u v + 1) (A+B) := by
  intro i j
  refine (norm_add_le (A i j) (B i j)).trans
    ((add_le_add (a.mono (le_max_left u v) i j) (b.mono (le_max_right u v) i j)).trans ?_)
  rw [exp_add, ←mul_two]
  exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp 1]) (exp_pos _).le

omit [Fintype I] in
lemma Noise.sub (a : Noise u A) (b : Noise v B) : Noise (max u v + 1) (A-B) := by
  have n : Noise v (-B) := by simpa [Noise] using b
  simpa [sub_eq_add_neg] using a.add n

lemma Guard.noise (a : Guard u A) : Noise u A := a.entry

lemma Noise.mul (a : Noise u A) (b : Noise v B) {w : ℝ}
    (d : (Nat.card I : ℝ) ≤ exp w) : Noise (w+(u+v)) (A*B) := by
  intro i j
  rw [Matrix.mul_apply]
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum fun k _ => (norm_mul_le ..).trans
    (mul_le_mul (a i k) (b k j) (norm_nonneg _) (exp_pos _).le)).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ←Nat.card_eq_fintype_card, exp_add w, exp_add u]
  exact mul_le_mul_of_nonneg_right d (by positivity)

lemma rk_add (A B : Matrix I I K) : (A+B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le ..)).trans
    (Submodule.finrank_add_le_finrank_add_finrank ..)

variable [DecidableEq I]

lemma ripple (up : 0 ≤ u) (d : (Nat.card I : ℝ) ≤ exp u)
    (a : Guard u A) (b : Guard u B) (e : Noise ε (A-B-R))
    (k : ℕ) :
    ∃ R', Noise (ε+k*(u*2+1)) ((A^k)-(B^k)-R') ∧ R'.rank ≤ k * R.rank := by
  induction k with
  | zero =>
    exact ⟨0, by simp [Noise, (exp_pos ε).le]⟩
  | succ k ih =>
    obtain ⟨T,n,r⟩ := ih
    refine ⟨T*B + (A^k)*R, ?_, ?_⟩
    · rw [pow_succ, pow_succ, show A^k*A-B^k*B-(T*B+A^k*R) =
        (A^k-B^k-T)*B + A^k*(A-B-R) from by simp only [sub_mul,mul_sub]; abel]
      refine ((n.mul b.noise d).add ((a.pow k).noise.mul e d)).mono ?_
      rw [Nat.cast_succ, ←le_sub_iff_add_le]
      exact max_le (by linarith) (by nlinarith [(Nat.cast_nonneg (α := ℝ) k)])
    · rw [Nat.succ_mul]
      exact (rk_add ..).trans (Nat.add_le_add
        ((Matrix.rank_mul_le_left ..).trans r) (Matrix.rank_mul_le_right ..))

lemma lantern_pow {C : Type*} (key : I → C) (up : 1 ≤ u) (d : (Nat.card I : ℝ) ≤ exp u)
    (a : Guard u A) (b : Guard u B) (e : Noise ε (A-B-R)) (en : ε ≤ 0)
    (supp : ∀ i j, key i ≠ key j → B i j = 0)
    (rank : (R.rank : ℝ) ≤ δ * Nat.card I) (k : ℕ) :
    Lantern (20*(k+1)*u) (k*δ) (ε+k*(u*2+1)) (fun i j => key i = key j) (A^k) := by
  obtain ⟨T,n,r⟩ := ripple (by linarith : 0 ≤ u) d a b e k
  have he : (k:ℝ) ≤ k*u := le_mul_of_one_le_right (by positivity) up
  have hz := Nat.cast_nonneg (α := ℝ) k
  have hn : Noise (6*(k+1)*u) T := by
    have t := ((a.pow k).noise.sub (b.pow k).noise).sub n
    rw [sub_sub_cancel,max_self] at t
    apply t.mono
    rw [←le_sub_iff_add_le]
    exact max_le (by linarith) (by linarith)
  have bs (m : ℕ) (i j) (h : key i ≠ key j) : (B^m) i j = 0 := by
    induction m generalizing j with
    | zero => simp [show i ≠ j from ne_of_apply_ne key h]
    | succ m ih =>
      rw [pow_succ, Matrix.mul_apply]
      apply Finset.sum_eq_zero; intro x _
      by_cases e' : key i = key x
      · rw [supp x j (fun e'' => h (e'.trans e'')),mul_zero]
      rw [ih x e',zero_mul]
  have r' : (T.rank : ℝ) ≤ k*δ*Nat.card I := by
    refine (Nat.cast_le (α := ℝ) |>.mpr r).trans ?_
    rw [Nat.cast_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left rank hz
  exact (lantern_of_rank (h := 6*(k+1)*u) (by linarith)
    (d.trans (exp_le_exp.mpr (by linarith)))
    ((a.pow k).mono (by linarith)) ((b.pow k).mono (by linarith)) hn (bs k) r' n).mono
    (by linarith) le_rfl le_rfl

end OAI.NumberTheory.RankCircuits.Glaze
