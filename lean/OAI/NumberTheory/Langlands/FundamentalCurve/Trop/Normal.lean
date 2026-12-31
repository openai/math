module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Term

/-! # Clearing denominators in tropical terms -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Trop

variable {k R : Type} [Field k] [CommRing R] [Algebra k R]

private def IntTerm (x : Trop k R) : Prop :=
  ∃ X Y : System k R, x = X.term - Y.term

namespace IntTerm
variable {x y : Trop k R}

private lemma add (hx : IntTerm x) (hy : IntTerm y) : IntTerm (x + y) := by
  obtain ⟨X, Y, rfl⟩ := hx
  obtain ⟨U, V, rfl⟩ := hy
  exact ⟨X * U, Y * V, by rw [System.term_mul, System.term_mul, sub_add_sub_comm]⟩

private lemma neg (hx : IntTerm x) : IntTerm (-x) := by
  obtain ⟨X, Y, rfl⟩ := hx
  exact ⟨Y, X, neg_sub ..⟩

private lemma nsmul (hx : IntTerm x) (n : ℕ) : IntTerm (n • x) := by
  obtain ⟨X, Y, rfl⟩ := hx
  exact ⟨X ^ n, Y ^ n, by rw [System.term_pow, System.term_pow, smul_sub]⟩

private lemma zsmul (hx : IntTerm x) (n : ℤ) : IntTerm (n • x) := by
  cases n with
  | ofNat n => simpa using hx.nsmul n
  | negSucc n => simpa using (hx.nsmul (n + 1)).neg

private lemma sup (hx : IntTerm x) (hy : IntTerm y) : IntTerm (x ⊔ y) := by
  obtain ⟨X, Y, rfl⟩ := hx
  obtain ⟨U, V, rfl⟩ := hy
  refine ⟨X * V ⊔ Y * U, Y * V, ?_⟩
  rw [System.term_sup, System.term_mul, System.term_mul, System.term_mul, sup_sub,
    add_sub_add_right_eq_sub, add_sub_add_left_eq_sub]

end IntTerm

lemma nsmul_sup (n : ℕ) (x y : Trop k R) : n • (x ⊔ y) = n • x ⊔ n • y := by
  ext t
  rw [map_nsmul, eval_sup, eval_sup, map_nsmul, map_nsmul]
  have h : Monotone (fun x : t.G => n • x) := fun _ _ h => nsmul_le_nsmul_right h _
  exact h.map_sup _ _

lemma nsmul_inf (n : ℕ) (x y : Trop k R) : n • (x ⊓ y) = n • x ⊓ n • y := by
  rw [← neg_inj, ← smul_neg, neg_inf, neg_inf, nsmul_sup, smul_neg, smul_neg]

private lemma common {x y : Trop k R}
    (hx : ∃ n : ℕ, 0 < n ∧ IntTerm (n • x)) (hy : ∃ n : ℕ, 0 < n ∧ IntTerm (n • y)) :
    ∃ n : ℕ, 0 < n ∧ IntTerm (n • x) ∧ IntTerm (n • y) := by
  obtain ⟨n, hn, hx⟩ := hx
  obtain ⟨m, hm, hy⟩ := hy
  exact ⟨n * m, mul_pos hn hm, by rw [mul_comm, mul_smul]; exact hx.nsmul _,
    by rw [mul_smul]; exact hy.nsmul _⟩

theorem exists_scaled (x : Trop k R) :
    ∃ n : ℕ, 0 < n ∧ ∃ X Y : System k R, n • x = X.term - Y.term := by
  change ∃ n : ℕ, 0 < n ∧ IntTerm (n • x)
  induction x with
  | mx s h =>
    let X := System.span k _ s.finite_toSet h
    exact ⟨1, by decide, X, 1, by rw [one_smul, System.term_one, sub_zero, X.term_eq_mx s rfl]⟩
  | zero => exact ⟨1, by decide, 1, 1, by simp⟩
  | add x y hx hy =>
    obtain ⟨n, hn, hx, hy⟩ := common hx hy
    exact ⟨n, hn, by rw [smul_add]; exact hx.add hy⟩
  | smul q x hx =>
    obtain ⟨n, hn, hx⟩ := hx
    refine ⟨n * q.den, mul_pos hn q.den_pos, ?_⟩
    rw [mul_smul, ← Nat.cast_smul_eq_nsmul ℚ q.den, ← mul_smul, Rat.den_mul_eq_num,
      Int.cast_smul_eq_zsmul, smul_comm n]
    exact hx.zsmul _
  | sup x y hx hy =>
    obtain ⟨n, hn, hx, hy⟩ := common hx hy
    exact ⟨n, hn, by rw [nsmul_sup]; exact hx.sup hy⟩
  | inf x y hx hy =>
    obtain ⟨n, hn, hx, hy⟩ := common hx hy
    refine ⟨n, hn, ?_⟩
    simpa only [nsmul_inf, neg_sup, neg_neg] using (hx.neg.sup hy.neg).neg

end OAI.NumberTheory.Langlands.FundamentalCurve.Trop
