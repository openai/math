module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Range

/-! Cutting unary live fees into arbitrarily small chips. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open PIT Ministry Supply Custodian Filter
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Worth.Mask S}
  {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}

variable {Q : Ministry.Floor r h e} {paint : Worth.Paint S r}

variable {d : Bool} {x y : Qty} {f : e.P.O.Fee}

lemma Yaw.nsmul (z : Yaw Q d y f) (v : e.Valid) {n : ℕ} (hn : 0 < n) :
    Yaw Q d (n • y) (n • f) := by
  simpa only [Rat.cast_natCast, Nat.cast_smul_eq_nsmul] using
    z.smul v (show 0 < (n : ℚ) by exact_mod_cast hn)

lemma Yaw.fund (z : Yaw Q d y f) (v : e.Valid) {j} (b : Broad e r paint x j) (n : ℕ) :
    Fund Q paint d (n • f) (x + n • y) j := by
  rcases n with _|n
  · rw [zero_smul, zero_smul, add_zero]; exact Or.inl ⟨rfl, b⟩
  · exact Or.inr ⟨_, _, rfl, b, z.nsmul v (Nat.succ_pos _)⟩

/-- Live fee subdivided arbitrarily finely: fewer than D chips
cost at most ε in the toll estimate. -/
lemma Yaw.chip (z : Yaw Q d y f) (v : e.Valid) (D : ℕ)
    {H ε : ℝ} (hH : 0 ≤ H) (bd : ∀ i, e.toll d f i ≤ H) (he : 0 < ε) :
    ∃ (t : Qty) (g : e.P.O.Fee) (N : ℕ), Yaw Q d t g ∧ y = N • t ∧ f = N • g ∧
      ∀ n : ℕ, n < D → ∀ i, e.toll d (n • g) i ≤ ε := by
  obtain ⟨N, h⟩ := exists_nat_gt ((D:ℝ) * H / ε)
  have hp : 0 < (N : ℝ) :=
    lt_of_le_of_lt (div_nonneg (mul_nonneg (Nat.cast_nonneg D) hH) he.le) h
  have hp' : 0 < (N : ℚ) := by exact_mod_cast hp
  have z' := z.smul v (inv_pos.mpr hp')
  rw [Rat.cast_inv, Rat.cast_natCast] at z'
  refine ⟨_, _, N, z', ?_, ?_, ?_⟩
  · rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ hp'.ne', one_smul]
  · rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  intro n hn i
  change n • ((N : ℝ)⁻¹ * e.toll d f i) ≤ ε
  rw [nsmul_eq_mul, mul_left_comm, inv_mul_le_iff₀ hp]
  refine (mul_le_mul_of_nonneg_left (bd i) (Nat.cast_nonneg n)).trans ?_
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hn.le) hH).trans
    ((div_lt_iff₀ he).mp h).le

end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
