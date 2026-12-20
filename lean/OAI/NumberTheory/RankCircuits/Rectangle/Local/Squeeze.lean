module
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.On
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.Split

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

open NumberField
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
  {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

variable {j : Shift J} {m : ℕ} {L : P.Lattice}

lemma pi_box {a b : ℕ} (h : P.e j * m + b ≤ P.e j * a) :
    P.pi ^ a ∈ box (P.X j ^ m) (P.U ^ b) := by
  have l : m ≤ a := le_of_mul_le_mul_left (by omega) (P.e_pos j)
  have e : P.e j * (a-m) + P.e j * m = P.e j * a := by
    rw [← mul_add, Nat.sub_add_cancel l]
  apply box_mono dvd_rfl (pow_dvd_pow P.U (show b ≤ P.e j * (a-m) by omega))
  rw [pow_mul]
  exact box_pow (P.pi_in j) (by omega)

lemma U_box {a b : ℕ} (h : P.e j * (m + a) ≤ b) :
    P.U ^ b ∈ box (P.X j ^ m) (P.pi ^ a) := by
  apply Ideal.mem_of_dvd _ (pow_dvd_pow P.U h)
  rw [pow_mul]
  exact box_pow (P.U_in j) (by omega)


lemma pp_uu {a b : ℤ} (onL : P.On (P.X j ^ m) L)
    (h : (P.e j : ℤ) * m ≤ (P.e j : ℤ) * a + b) :
    (P.pp ^ a * P.uu ^ b) ◉ L ≤ L := by
  have e : (0:ℤ) ≤ P.e j := by positivity
  rcases a with a | a
  · rcases b with b|b
    · change (P.pp ^ (a:ℤ) * P.uu ^ (b:ℤ)) ◉ L ≤ L
      rw [zpow_natCast,zpow_natCast,shift_mul]
      exact le_trans (shift_mono _ (P.uu_le _ _)) (P.pp_le _ _)
    · change (P.pp ^ (a:ℤ) * P.uu ^ (-((b+1:ℕ):ℤ))) ◉ L ≤ L
      rw [zpow_neg,zpow_natCast,zpow_natCast, ← shift_le_shift (P.uu ^ (b+1)),
        ← shift_mul,mul_comm (P.pp ^ a), ← mul_assoc,mul_inv_cancel,one_mul]
      rw [← unit_scale (P.pp ^ a),P.pp_pow]
      exact onL.scale_box (P.pi_box (by
        change _ ≤ (P.e j:ℤ) * a + (-((b+1:ℕ):ℤ)) at h
        rw [← sub_eq_add_neg] at h
        exact_mod_cast (le_sub_iff_add_le.mp h)))
          (P.uu_pow _)
  · change _ ≤ (P.e j:ℤ) * (-((a+1:ℕ):ℤ)) + b at h
    have b0 : 0 ≤ b := by
      rw [mul_neg] at h
      have : (0:ℤ) ≤ P.e j * (m:ℤ) := by positivity
      have : (0:ℤ) ≤ P.e j * ((a+1:ℕ):ℤ) := by positivity
      omega
    lift b to ℕ using b0
    rw [zpow_negSucc,zpow_natCast, ← shift_le_shift (P.pp ^ (a+1)),
      ← shift_mul, ← mul_assoc,mul_inv_cancel,one_mul]
    rw [← unit_scale (P.uu ^ b),P.uu_pow]
    refine onL.scale_box (P.U_box ?_) (P.pp_pow _)
    rw [mul_neg] at h
    rw [mul_add, ← Int.ofNat_le, Int.natCast_add, Int.natCast_mul, Int.natCast_mul]
    omega

end OAI.NumberTheory.RankCircuits.WPrism
