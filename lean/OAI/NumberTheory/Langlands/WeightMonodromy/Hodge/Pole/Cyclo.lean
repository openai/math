module

public import OAI.NumberTheory.Langlands.Tilt.EpsPow

/-!
# Coordinates of the cyclotomic parameter
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole

open ArithmeticGeometry.Langlands

variable {p : ℕ} [Fact p.Prime]

local notation "F" => Tilt p (Cp p)
local notation "ε" => Subtype.val (Tilt.eps p)

def root (p : ℕ) [Fact p.Prime] (n : ℕ) : Tilt p (Cp p) where
  val k := (Tilt.eps p).val.val (n+k)
  val_pow_p k := by rw [← Nat.add_assoc, Tilt.val_pow_p]

def zeta (p : ℕ) [Fact p.Prime] (n : ℕ) := (root p n).sharp

theorem root_zero : root p 0 = ε := Tilt.ext (fun k => congrArg (ε).val (Nat.zero_add k))

theorem root_add_pow (m n : ℕ) : root p (m+n) ^ p^n = root p m := by
  ext k
  simp only [Tilt.val_pow, root, Nat.add_right_comm m n, Tilt.val_pow_p_pow]

theorem root_pow (n : ℕ) : root p n ^ p^n = ε := by
  simpa only [Nat.zero_add, root_zero] using root_add_pow (p := p) 0 n

theorem root_one : root p 1 = (Tilt.epsRoot p).val := by
  apply (AG.pfrobEquiv F p).injective
  change root p 1 ^ p = (Tilt.epsRoot p).val ^ p
  have h := root_pow (p := p) 1
  rw [pow_one] at h
  exact h.trans (congrArg Subtype.val (Tilt.epsRoot_pow p).symm)

theorem zeta_prim (n : ℕ) : IsPrimitiveRoot (zeta p n) (p^n) := Tilt.val_eps_primitive p n

theorem zeta_add_pow (m n : ℕ) : zeta p (m+n) ^ p^n = zeta p m := by
  rw [zeta, ← map_pow, root_add_pow]; rfl

theorem real_prime (p : ℕ) [Fact p.Prime] : 2 ≤ (p : ℝ) := by
  exact_mod_cast (Fact.out : p.Prime).two_le

theorem prime_pos (p : ℕ) [Fact p.Prime] : 0 < (p : ℝ) := by linarith [real_prime p]

theorem norm_of_root {x : Cp p} {n : ℕ} (hx : x ^ p^n = 1) : ‖x‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (pow_ne_zero n (Fact.out : p.Prime).ne_zero)).mp
  rw [← norm_pow, hx, norm_one, one_pow]

theorem norm_zeta (n : ℕ) : ‖zeta p n‖ = 1 := norm_of_root (zeta_prim n).pow_eq_one

theorem norm_root (n : ℕ) : ‖root p n‖ = 1 := by rw [← Tilt.norm_sharp]; exact norm_zeta n

theorem deep_sharp {z : F} (hz : ‖z‖ ≤ 1) {r : ℝ} (hr : r ≤ 1) :
    Deep p (z.sharp - 1) r ↔ Deep p (z - 1) r := by
  have h := Tilt.norm_sharp_add_sub_le (z-1) 1
  have hz' := (deep_zero_iff (p := p)).mpr hz
  rw [sub_add_cancel, map_one, norm_one,
    max_eq_right (deep_zero_iff.mp (hz'.sub deep_one)), mul_one] at h
  have hd : Deep p ((z.sharp - 1) - (z-1).sharp) 1 := by
    rw [sub_sub, add_comm, Deep, pRad, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_one]
    exact h
  have eq : Deep p (z-1) r ↔ Deep p (z-1).sharp r := by simp [Deep]
  rw [eq]
  constructor
  · intro hy
    simpa only [sub_sub_cancel] using hy.sub (hd.mono hr)
  · intro hy
    simpa only [sub_add_cancel] using (hd.mono hr).add hy

theorem eps_norm : ‖ε‖ = 1 := Tilt.norm_eps p

theorem eps_deep : Deep p (ε - 1) 1 := by
  rw [← deep_sharp eps_norm.le le_rfl, Tilt.sharp_eps, sub_self]
  exact deep_zero

theorem eps_ne : ε - 1 ≠ 0 := by
  refine sub_ne_zero.mpr ?_
  intro he
  exact zero_ne_one ((Tilt.injective_epsPow p) (by simp only [Tilt.epsPow_zero, Tilt.epsPow_one, he]))

theorem zeta_deep (m : ℕ) : Deep p (zeta p m - 1) ((p : ℝ)^m)⁻¹ := by
  have hb : 1 ≤ (p : ℝ)^m := one_le_pow₀ (by linarith [real_prime p])
  rw [zeta, deep_sharp (norm_root m).le (inv_le_one_of_one_le₀ hb)]
  by_cases hz : root p m - 1 = 0
  · rw [hz]; exact deep_zero
  obtain ⟨d, hd⟩ := exists_depth p hz
  have h := hd.pow (p^m)
  rw [sub_pow_char_pow, one_pow, root_pow, Nat.cast_pow] at h
  exact hd.deep.mono ((inv_le_iff_one_le_mul₀' (by linarith)).mpr (eps_deep.le h.shallow))

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole
