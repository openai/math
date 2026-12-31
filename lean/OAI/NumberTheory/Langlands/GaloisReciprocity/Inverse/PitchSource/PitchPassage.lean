module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse.PitchSource.PitchPlay

/-!
# Pitch play on a quotient
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse.PitchSource

variable {K : Type} [Group K] [TopologicalSpace K]
    {τ : URep K} {d : ℕ} {good : Nat.Primes → Prop} {h : Nat.Primes → K}
    {H : HeightPack τ d good h} [NumberField H.E]
    {g : Nat.Primes → Prop} {v : FinPlace H.E} {k : ℕ}
    (P : PitchSource H g v k)
    {L : Type} [Group L] [TopologicalSpace L] {r : ℕ}

theorem play_quot (π : K →ₜ* L) (hsurj : Function.Surjective π)
    (V : L → Fin r → ℝ)
    (A B : Matrix (Fin τ.dim) (Fin τ.dim) ℂ →ₗ[ℝ] (Fin r → ℝ))
    (hA : ∀ x, V (π x) = A (τ.ρ x⁻¹))
    (hB : ∀ x, V (π x) = B (τ.ρ x))
    (hdot : ∀ x y, V (π x) ⬝ᵥ V (π y) = (τ.char (x⁻¹ * y)).re)
    {α β : TimeGroup L → Fin r → ℝ}
    (ha : ∀ z, α z = Real.exp (-(P.kit.s * z.1.toAdd)) • V z.2)
    (hb : ∀ z, β z = Real.exp (P.kit.s * z.1.toAdd) • V z.2)
    {Step : Nat.Primes → TimeGroup L → Prop}
    (hstep : ∀ p, g p → ∀ y, Step p y →
      y.1.toAdd = Real.log p.val ∧ IsConj y.2 (π (h p))) :
    P.kit.Play (algebraMap H.E ℝ) α β Step := by
  let q : TimeGroup K →* TimeGroup L :=
    (MonoidHom.fst ..).prod (π.toMonoidHom.comp (MonoidHom.snd ..))
  let S (p : Nat.Primes) (y : TimeGroup K) : Prop :=
    y.1.toAdd = Real.log p.val ∧ ∃ u, y.2 = u * h p * u⁻¹
  have hlift (p) (hp : g p) (y) (hy : Step p y) : ∃ z, S p z ∧ q z = y := by
    obtain ⟨ht, hc⟩ := hstep p hp y hy
    obtain ⟨l, hl⟩ := isConj_iff.mp hc.symm
    obtain ⟨u, rfl⟩ := hsurj l
    exact ⟨⟨y.1, u * h p * u⁻¹⟩, ⟨ht, u, rfl⟩,
      Prod.ext rfl (show π (u * h p * u⁻¹) = y.2 by rw [map_mul, map_mul, map_inv, hl])⟩
  have hq : Function.Surjective q := by
    intro z
    obtain ⟨u, hu⟩ := hsurj z.2
    exact ⟨⟨z.1, u⟩, Prod.ext rfl hu⟩
  have hu : P.kit.Play (algebraMap H.E ℝ) (α ∘ q) (β ∘ q) S := by
    apply P.play (MonoidHom.id _) A B _ _ _ (fun _ _ _ => id)
    · intro x y
      rw [← hA, ← hB]
      exact hdot x y
    · intro z
      rw [Function.comp_apply, ha, ← hA]
      rfl
    · intro z
      rw [Function.comp_apply, hb, ← hB]
      rfl
  constructor
  · intro p y hp hy z l
    obtain ⟨y, hy', rfl⟩ := hlift p hp y hy
    obtain ⟨z, rfl⟩ := hq z
    simpa only [Function.comp_apply, map_mul, map_zpow] using hu.contract hp hy' z l
  · intro p y hp hy z l i
    obtain ⟨y, hy', rfl⟩ := hlift p hp y hy
    obtain ⟨z, rfl⟩ := hq z
    simpa only [Function.comp_apply, map_mul, map_zpow] using hu.row hp hy' z l i
  · intro p y hp hy z l i
    obtain ⟨y, hy', rfl⟩ := hlift p hp y hy
    obtain ⟨z, rfl⟩ := hq z
    simpa only [Function.comp_apply, map_mul, map_zpow] using hu.col hp hy' z l i

end OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse.PitchSource
