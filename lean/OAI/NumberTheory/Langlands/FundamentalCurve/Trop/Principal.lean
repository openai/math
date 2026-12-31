module

public import OAI.NumberTheory.Langlands.FundamentalCurve.TropBasic

/-!
# Principal terms on a tropical lattice
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Trop

variable {k R S : Type} [Field k]
  [CommRing R] [Algebra k R]
  [CommRing S] [Algebra k S]

variable (k) in
lemma prin_zpow (u : Rˣ) (m : ℤ) : prin k (u ^ m) = m • prin k u := by
  cases m with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast, natCast_zsmul] using prin_pow k u n
  | negSucc n =>
    rw [zpow_negSucc, prin_inv, prin_pow, show Int.negSucc n = -(n.succ : ℤ) from rfl, neg_smul, natCast_zsmul]

variable (k R) in
/-- Principal terms with rational coefficients. -/
def principals : Submodule ℚ (Trop k R) where
  carrier := {D | ∃ n : ℕ, 0 < n ∧ ∃ u : Rˣ, n • D = prin k u}
  zero_mem' := ⟨1, by decide, 1, by simp⟩
  add_mem' := by
    rintro D E ⟨n, hn, u, hu⟩ ⟨m, hm, v, hv⟩
    refine ⟨n * m, Nat.mul_pos hn hm, u ^ m * v ^ n, ?_⟩
    rw [prin_mul, prin_pow, prin_pow, ← hu, ← hv, smul_add, ← mul_smul, ← mul_smul,
      Nat.mul_comm]
  smul_mem' := by
    rintro c D ⟨n, hn, u, hu⟩
    refine ⟨n * c.den, Nat.mul_pos hn c.den_pos, u ^ c.num, ?_⟩
    rw [prin_zpow, ← hu, mul_smul, smul_comm c.num n]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul ℚ, ← mul_smul, Rat.den_mul_eq_num]
    simp only [Int.cast_smul_eq_zsmul]

lemma mem_principals {D : Trop k R} :
    D ∈ principals k R ↔ ∃ n : ℕ, 0 < n ∧ ∃ u : Rˣ, n • D = prin k u := Iff.rfl

variable (k) in
lemma prin_mem_principals (u : Rˣ) : prin k u ∈ principals k R :=
  ⟨1, by decide, u, one_smul _ _⟩

lemma map_mem_principals (f : R →ₐ[k] S) {D : Trop k R} (h : D ∈ principals k R) :
    map f D ∈ principals k S := by
  obtain ⟨n, hn, u, hu⟩ := h
  exact ⟨n, hn, Units.map f.toMonoidHom u, by rw [← map_nsmul, hu, map_prin]⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Trop
