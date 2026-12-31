module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse.PitchSource
public import OAI.NumberTheory.Langlands.TimeGroup

/-!
# Realization on row/column vectors

Translate the Krylov recurrence to any row/column coordinate model
of the matrices using real-linear maps and the known dot products.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse.PitchSource

variable {G K : Type} [Group G] [Group K] [TopologicalSpace K]
    {τ : URep K} {d : ℕ} {good : Nat.Primes → Prop} {h : Nat.Primes → K}
    {H : HeightPack τ d good h} [NumberField H.E]
    {g : Nat.Primes → Prop} {v : FinPlace H.E} {k : ℕ}

-- The real scalar multiplying the unitary part.
private def amp (s : ℕ) (z : TimeGroup K) : ℝ := Real.exp (s * z.1.toAdd)

omit [TopologicalSpace K] in
private lemma amp_step {p : Nat.Primes} {y : TimeGroup K}
    (hy : y.1.toAdd = Real.log p.val) (s : ℕ) (z : TimeGroup K) (l : ℤ) :
    amp s (z * y ^ l) = amp s z * ((p.val : ℝ)^s)^l := by
  have hpos : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
  have ht : ((z * y ^ l).1.toAdd) = z.1.toAdd + l * Real.log p.val := by simp [hy,zsmul_eq_mul]
  have he (x : ℝ) : Real.exp (l*x) = Real.exp x ^ l := by
    exact_mod_cast Complex.exp_int_mul x l
  unfold amp
  rw [ht, mul_add, mul_left_comm (s : ℝ), Real.exp_add, he,
    Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hpos]

variable (P : PitchSource H g v k)

private lemma through {p} (hp : g p) {r : ℕ}
    (L : Matrix (Fin τ.dim) (Fin τ.dim) ℂ →ₗ[ℝ] (Fin r → ℝ))
    (f : ℤ → Fin r → ℝ) (hf : ∀ j, f j = L (powered τ P.kit.s p (h p) j))
    (l : ℤ) (i : Fin τ.dim) :
    f (l + i.val) = ∑ j : Fin τ.dim,
      algebraMap H.E ℝ ((P.kit.B p ^ l).val i j : H.E) • f j.val := by
  rw [hf, P.recurrence hp, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [algebraMap_smul, map_smul, hf]
  rfl

private lemma powered_real (s : ℕ) (p : Nat.Primes) (x : K) (j : ℤ) :
    powered τ s p x j = ((p.val : ℝ)^s)^j • τ.ρ (x^j) := by
  rw [powered, ← algebraMap_smul ℂ (((p.val : ℝ)^s)^j)]
  simp

public theorem play {r : ℕ} (φ : G →* TimeGroup K)
    (A B : Matrix (Fin τ.dim) (Fin τ.dim) ℂ →ₗ[ℝ] (Fin r → ℝ))
    (hdot : ∀ x y, A (τ.ρ x⁻¹) ⬝ᵥ B (τ.ρ y) = (τ.char (x⁻¹ * y)).re)
    {α β : G → Fin r → ℝ}
    (ha : ∀ z, α z = Real.exp (-(P.kit.s * ((φ z).1.toAdd))) • A (τ.ρ ((φ z).2⁻¹)))
    (hb : ∀ z, β z = Real.exp (P.kit.s * ((φ z).1.toAdd)) • B (τ.ρ (φ z).2))
    {Step : Nat.Primes → G → Prop}
    (hstep : ∀ p, g p → ∀ y, Step p y →
      (φ y).1.toAdd = Real.log p.val ∧ ∃ u, (φ y).2 = u * h p * u⁻¹) :
    P.kit.Play (algebraMap H.E ℝ) α β Step := by
  simp only [Real.exp_neg] at ha
  change ∀ z, α z = (amp P.kit.s (φ z))⁻¹ • _ at ha
  change ∀ z, β z = amp P.kit.s (φ z) • _ at hb
  have sndpow (x : TimeGroup K) (i : ℤ) : (x^i).2 = x.2^i := by simp
  constructor
  · intro p y hp hy z l
    obtain ⟨ht,u,hu⟩ := hstep p hp y hy
    rw [ha, hb, map_mul, map_zpow, smul_dotProduct, dotProduct_smul, hdot, amp_step ht,
      ← mul_smul, inv_mul_cancel_left₀ (show amp P.kit.s (φ z) ≠ 0 from Real.exp_ne_zero _),
      Prod.snd_mul, sndpow, inv_mul_cancel_left, hu, conj_zpow]
    have hx (x) : τ.char (u * x * u⁻¹) = τ.char x := by
      unfold URep.char
      rw [map_mul, Matrix.trace_mul_comm, ← map_mul, inv_mul_cancel_left]
    rw [hx]
    have ht' := P.contraction hp l
    rw [powered_real, Matrix.trace_smul] at ht'
    have he := congrArg Complex.re ht'
    rw [Complex.smul_re] at he
    exact he
  · intro p y hp hy z l i
    obtain ⟨ht,u,hu⟩ := hstep p hp y hy
    refine P.through hp ((amp P.kit.s (φ z))⁻¹ • A.comp
      (LinearMap.mulLeftRight _ (τ.ρ u, τ.ρ (u⁻¹ * (φ z).2⁻¹))))
      (fun j => α (z * y ^ (-j))) ?_ l i
    intro j
    rw [ha,map_mul,map_zpow,amp_step ht, Prod.snd_mul,mul_inv_rev,sndpow,
      zpow_neg, inv_inv, hu, conj_zpow, powered_real, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.mulLeftRight_apply, mul_smul_comm, smul_mul_assoc,
      ← map_mul, ← map_mul, map_smul]
    rw [zpow_neg, mul_comm _ (amp _ _)⁻¹]
    simp only [mul_inv_rev, inv_inv, mul_smul, mul_assoc]
  · intro p y hp hy z l i
    obtain ⟨ht,u,hu⟩ := hstep p hp y hy
    refine P.through hp (amp P.kit.s (φ z) • B.comp
      (LinearMap.mulLeftRight _ (τ.ρ ((φ z).2 * u), τ.ρ (u⁻¹))))
      (fun j => β (z * y ^ j)) ?_ l i
    intro j
    rw [hb,map_mul,map_zpow,amp_step ht, Prod.snd_mul,sndpow,
      hu, conj_zpow, powered_real, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.mulLeftRight_apply, mul_smul_comm, smul_mul_assoc,
      ← map_mul, ← map_mul, map_smul]
    simp only [mul_smul,mul_assoc]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse.PitchSource
