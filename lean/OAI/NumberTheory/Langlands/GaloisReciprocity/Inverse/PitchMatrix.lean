module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse.PitchBound
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse.KrylovPower
import OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse.PitchSize.PitchPower
import OAI.NumberTheory.Langlands.Matrix.CharpolySmul
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Arithmetic recurrence for pitch matrices
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse

variable {n : ℕ} {K : Type*} [Group K]
  (ρ : K →* Matrix (Fin n) (Fin n) ℂ) {p : Nat.Primes} {h : K}

private theorem scaled_unit (h : K) (s : ℂ) (hs : s ≠ 0) :
    ∃ A : (Matrix (Fin n) (Fin n) ℂ)ˣ, ∀ k : ℤ, (A ^ k).val = s ^ k • ρ (h ^ k) := by
  let f : Multiplicative ℤ →* Matrix (Fin n) (Fin n) ℂ := {
    toFun k := s ^ k.toAdd • ρ (h ^ k.toAdd)
    map_one' := by simp
    map_mul' := by intros; simp [zpow_add₀ hs, zpow_add, mul_smul]; exact smul_comm .. }
  refine ⟨f.toHomUnits (Multiplicative.ofAdd 1), fun k => ?_⟩
  rw [← map_zpow]
  have hz : Multiplicative.ofAdd (1 : ℤ) ^ k = Multiplicative.ofAdd k := by
    rw [← ofAdd_zsmul, smul_eq_mul, mul_one]
  rw [hz]
  rfl


private theorem det_sign {s : ℂ} (hs : s ≠ 0)
    (he : (s • ρ h).charpoly = (s • ρ h⁻¹).charpoly) :
    (ρ h).det ^ 2 = 1 := by
  have hm : (s • ρ h).det = (s • ρ h⁻¹).det := by
    rw [Matrix.det_eq_sign_charpoly_coeff, Matrix.det_eq_sign_charpoly_coeff, he]
  rw [Matrix.det_smul, Matrix.det_smul] at hm
  have hd := mul_left_cancel₀ (pow_ne_zero _ hs) hm
  rw [pow_two]
  nth_rw 2 [hd]
  rw [← Matrix.det_mul, ← map_mul, mul_inv_cancel, map_one, Matrix.det_one]

variable {E : Type*} [Field E] {i : E →+* ℂ}

private theorem coeff_zero_sq {d : ℕ} {c : E}
    (hd : (ρ h).det ^ 2 = 1)
    (hc : (((p.val : ℂ) ^ d) • ρ h).charpoly.coeff 0 = i c) :
    c ^ 2 = ((p.val : E)^(d*n)) ^ 2 := by
  have e := Matrix.det_eq_sign_charpoly_coeff (((p.val : ℂ) ^ d) • ρ h)
  rw [Matrix.det_smul, Fintype.card_fin, hc] at e
  have e' := congrArg (· ^ 2) e
  rw [mul_pow, mul_pow, hd, mul_one, ←pow_mul _ d n,
      show ((-1 : ℂ)^n)^2 = 1 by rw [pow_right_comm]; simp, one_mul] at e'
  apply i.injective
  rw [map_pow, map_pow, map_pow, map_natCast]
  exact e'.symm


variable {d g s : ℕ}

private theorem scaled_coeff (hp : 3 ≤ p.val) (hs : d ≤ s) (j : Fin n) {x : E}
    (hc : (((p.val : ℂ)^d) • ρ h).charpoly.coeff j = i x)
    (hx : PitchSize p 0 g x) :
    ∃ y, (((p.val : ℂ)^s) • ρ h).charpoly.coeff j = i y ∧ PitchSize p 0 (s*n + g) y := by
  refine ⟨(p.val : E)^((s-d)*(n-j.val)) * x, ?_, ?_⟩
  · have he : (p.val : ℂ)^s • ρ h = (p.val : ℂ)^(s-d) • ((p.val : ℂ)^d • ρ h) := by
      rw [← mul_smul, ←pow_add, Nat.sub_add_cancel hs]
    rw [he, Matrix.charpoly_smul_coeff, hc, map_mul, map_pow, map_natCast, pow_mul,
        Fintype.card_fin]
  · exact ((PitchSize.prime_pow hp _).mul hx).mono le_rfl
      (add_le_add_left (Nat.mul_le_mul (Nat.sub_le ..) (Nat.sub_le ..)) g)

/-- Krylov recurrence and power bounds at one pitch. Input: at scale
d, the scaled characteristic polynomial is unchanged under inversion of h,
and coefficient lifts are integral with log-house control. Output at
any higher scale s. -/
public theorem pitch_matrix [NeZero n] [CharZero E]
    (hp : 3 ≤ p.val)
    (he : ((p.val : ℂ)^d • ρ h).charpoly = ((p.val : ℂ)^d • ρ h⁻¹).charpoly)
    (hc : ∀ j : Fin n, ∃ x, ((p.val : ℂ)^d • ρ h).charpoly.coeff j = i x ∧ PitchSize p 0 g x)
    (hs : d ≤ s) :
    ∃ B : (Matrix (Fin n) (Fin n) E)ˣ, ∀ k : ℤ,
      let f := fun l : ℤ => ((p.val : ℂ)^s)^l • ρ (h ^ l)
      let C := n + (s*n + g)
      (∀ a, ∑ j : Fin n, i ((B ^ k).val a j) • f j.val = f (k + a.val)) ∧
      i (B ^ k).val.trace = (f k).trace ∧
      (∀ a b, PitchBound C p k ((B ^ k).val a b)) ∧ PitchBound C p k (B ^ k).val.trace := by
  have hp' : (p.val : ℂ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  have hd := det_sign ρ (pow_ne_zero _ hp') he
  have hh (j : Fin n) := (hc j).elim fun _ h => scaled_coeff ρ hp hs j h.1 h.2
  choose c hc' hc'' using hh
  obtain ⟨A, ha⟩ := scaled_unit ρ h _ (pow_ne_zero s hp')
  have ha1 : A.val = (p.val : ℂ)^s • ρ h := by simpa using ha 1
  have h0 := sq_eq_sq_iff_eq_or_eq_neg.mp (coeff_zero_sq ρ hd (hc' 0))
  obtain ⟨B,hB⟩ := krylov_power hp i A c (by rw [ha1]; exact hc') hc'' h0
    (show s*n ≤ n + (s*n + g) by omega) le_rfl
  refine ⟨B, ?_⟩
  intro k
  obtain ⟨hr,ht,hb⟩ := hB k
  dsimp only
  refine ⟨?_, by rw [← ha]; exact ht, hb⟩
  intro a
  simp_rw [←ha, zpow_add, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val]
  exact hr a

end OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse
