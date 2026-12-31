module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Cyclo
public import OAI.ArithmeticGeometry.Langlands.Cyclo

/-!
# Detecting the cyclotomic congruence class
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole

open ArithmeticGeometry.Langlands

variable {p : ℕ} [Fact p.Prime]

local notation "F" => Tilt p (Cp p)
local notation "ε" => Subtype.val (Tilt.eps p)

theorem deep_pow_sub {x y : Cp p} (hx : Deep p x 0) (hy : Deep p y 0) {D : ℝ}
    (hd : Deep p (x - y) D) (n : ℕ) : Deep p (x^n - y^n) D := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    refine Deep.trans (y := y^n * x) ?_ ?_
    · rw [← sub_mul]; exact ih.mul_of_zero hx
    · rw [← mul_sub]; exact (hy.pow_zero n).mul_of_zero_left hd

open Finset

theorem deep_geo_sub {x y : Cp p} (hx : Deep p x 0) (hy : Deep p y 0) {D : ℝ}
    (hd : Deep p (x - y) D) (n : ℕ) :
    Deep p (∑ i ∈ range n, x ^ i - ∑ i ∈ range n, y ^ i) D := by
  rw [← sum_sub_distrib]
  exact deep_sum fun i _ => deep_pow_sub hx hy hd i

private theorem depth_p (p : ℕ) [Fact p.Prime] : Depth p (p : Cp p) 1 := by
  rw [Depth, ← map_natCast (algebraMap ℚ_[p] (Cp p)), norm_algebraMap', Padic.norm_p]
  rw [pRad, Real.rpow_neg (Nat.cast_nonneg p), Real.rpow_one]

private theorem rigid {x : Cp p} {k : ℕ} (hx : x ^ p^k = 1)
    (hd : Deep p (x - 1) (k+1)) : x = 1 := by
  have hg := deep_geo_sub (deep_zero_iff.mpr (norm_of_root hx).le) deep_one hd (p^k)
  simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_pow] at hg
  have hn : Depth p ((p : Cp p)^k) k := by simpa using (depth_p p).pow k
  have hne := (hn.of_sub hg (by linarith)).ne_zero
  have he := geom_sum_mul x (p^k)
  rw [hx, sub_self] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hne)

private theorem sep {x y : Cp p} {k : ℕ} (hx : x ^ p^k = 1) (hy : y ^ p^k = 1)
    (hd : Deep p (x - y) (k+1)) : x = y := by
  have hys : Depth p y 0 := depth_zero_iff.mpr (norm_of_root hy)
  apply (div_eq_one_iff_eq hys.ne_zero).mp
  apply rigid (k := k)
  · rw [div_pow, hx, hy, div_one]
  · rw [div_sub_one hys.ne_zero]
    simpa only [sub_zero] using hd.div hys.shallow

private theorem smul_zeta (g : Gp p) (k : ℕ) :
    g • zeta p k = zeta p k ^ ((cyclo ℚ_[p] p g).val.toZModPow k).val := by
  change g • algebraMap _ _ (Sen.zeta p k) = (algebraMap _ (Cp p) (Sen.zeta p k)) ^ _
  rw [Cp.smul_algebraMap, ← map_pow]
  rw [← cyclo_spec p g _ (Sen.zeta_primitive p k).pow_eq_one]
  rfl

theorem detect (g : Gp p) (k c : ℕ)
    (hd : Deep p (g • zeta p k - zeta p k ^ c) (k+1)) :
    Deep p (cycloQ ℚ_[p] p g - c) k := by
  rw [smul_zeta] at hd
  have hp := zeta_prim (p := p) k
  have hy (n : ℕ) : (zeta p k ^ n) ^ p^k = 1 := by
    rw [pow_right_comm, hp.pow_eq_one, one_pow]
  let x := (cyclo ℚ_[p] p g).val
  have he : x.toZModPow k = PadicInt.toZModPow k c := by
    apply ZMod.val_injective
    apply hp.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
    rw [sep (hy _) (hy _) hd, map_natCast, ZMod.val_natCast, hp.eq_orderOf, pow_mod_orderOf]
  have hs : ‖x - c‖ ≤ (p : ℝ)^(-(k : ℤ)) := by
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
      map_sub, he, sub_self]
  have ht : ((x - c : ℤ_[p]) : ℚ_[p]) = cycloQ ℚ_[p] p g - c := by simp [x, cycloQ_apply]
  rw [Deep, ← ht, pRad, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast]
  rw [zpow_neg, zpow_natCast] at hs
  exact hs

/-- If the sharp coordinate at level j almost equals ζⱼ raised to c ≡ 1 (mod p),
the motion takes ξ to a negligible element. -/
theorem geo (y : F →+* F) {j c : ℕ} {D : ℝ} (hj : 1 ≤ j)
    (hc : zeta p 1 ^ c = zeta p 1) (hD : 0 < D)
    (h : Deep p ((y (root p j)).sharp - zeta p j ^ c) D) :
    Deep p (∑ i ∈ range p, (y (Tilt.epsRoot p).val).sharp ^ i) D := by
  let a := (y (Tilt.epsRoot p).val).sharp
  have hz : Depth p (zeta p 1) 0 := depth_zero_iff.mpr (norm_zeta 1)
  have hd : Deep p (a - zeta p 1) D := by
    have hr : root p j ^ p ^ (j - 1) = (Tilt.epsRoot p).val := by
      simpa only [Nat.add_sub_of_le hj, root_one] using root_add_pow (p := p) 1 (j - 1)
    have hz' : zeta p j ^ p ^ (j - 1) = zeta p 1 := by
      simpa only [Nat.add_sub_of_le hj] using zeta_add_pow (p := p) 1 (j - 1)
    have hzc : Depth p (zeta p j ^ c) 0 := depth_zero_iff.mpr (by rw [norm_pow, norm_zeta, one_pow])
    have hh := deep_pow_sub (hzc.of_sub h hD).deep hzc.deep h (p ^ (j-1))
    rwa [← map_pow, ← map_pow, hr, pow_right_comm, hz', hc] at hh
  have hg := deep_geo_sub (hz.of_sub hd hD).deep hz.deep hd p
  have hp : IsPrimitiveRoot (zeta p 1) p := by simpa using zeta_prim (p := p) 1
  rwa [hp.geom_sum_eq_zero (Fact.out : p.Prime).one_lt, sub_zero] at hg

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole
