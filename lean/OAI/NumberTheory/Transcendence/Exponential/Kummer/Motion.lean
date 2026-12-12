module

public import OAI.NumberTheory.Transcendence.Exponential.Kummer.Group
public import OAI.NumberTheory.Transcendence.Groups.Motion.Defs
public import OAI.NumberTheory.Transcendence.PadicLogarithms.LogData

import OAI.NumberTheory.Transcendence.Groups.Motion.Basic
import OAI.NumberTheory.Transcendence.Shared.PadicSpread

/-!
# Motion for simultaneous Kummer matrices

Using openness. For a polynomial nonvanishing on the simultaneous group
we can arrange that the scalar parameter is a prescribed power. Spreading
out the parameters gives us residual nonvanishing on a Galois element.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Kummer

open Groups Matrix Filter PadicLogarithms Arith.Local
open MvPolynomial (aeval)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {K : IntermediateField ℚ ℂ} [NumberField K]
variable {S : Set Nat.Primes}

theorem motion (L : LogData K ι)
    (hi : ∀ e : ι → ℤ, ∏ i, L.alpha i ^ e i = 1 → e = 0)
    (ρ : ↥S × ↥(GK K) → GL (Rows ι) ℂ)
    (hρ : ∀ (p : S) (σ : GK K), ∃ g : GL (Rows ι) ℤ_[p.val.val],
      GeneralLinearGroup.map (stdEmbInt _) g = ρ (p, σ) ∧
      GeneralLinearGroup.map PadicInt.toZMod g =
        point (modCyc _ σ) (L.kum _ σ)) :
    Motion (group ι) S ρ := by
  obtain ⟨d, hd, e, he, hopen⟩ := L.exists_gal hi
  rintro f ⟨_, ⟨⟨a,b⟩,rfl⟩, h⟩
  let z := aeval (glValues (point a b)) f
  have hz : z ≠ 0 := h

  -- Algebra of parameters and preservation of the polynomial witness
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq a.val he
  have hne : c ≠ 0 := by rintro rfl; exact a.ne_zero (hc.symm.trans (zero_pow he.ne'))
  let R := Algebra.adjoin ℤ (insert z⁻¹ (insert c (insert c⁻¹ (Set.range b))))
  let c' : Rˣ :=
    ⟨⟨c, Algebra.subset_adjoin (by simp)⟩, ⟨c⁻¹, Algebra.subset_adjoin (by simp)⟩,
      Subtype.ext (mul_inv_cancel₀ hne), Subtype.ext (inv_mul_cancel₀ hne)⟩
  let b' (i) : R := ⟨b i, Algebra.subset_adjoin (by simp)⟩
  let ψ := R.val.toRingHom
  have ha : Units.map ψ (c' ^ e) = a := by
    rw [map_pow]
    exact Units.ext hc
  have hu : IsUnit (aeval (glValues (point (c' ^ e) b')) f) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨z⁻¹, Algebra.subset_adjoin (by simp)⟩, ?_⟩
    apply (show Function.Injective ψ from Subtype.val_injective)
    rw [map_mul, ← aeval_glValues_map_int, map_point, ha, map_one]
    exact mul_inv_cancel₀ hz
  have : Algebra.FiniteType ℤ R :=
    R.fg_iff_finiteType.mp <| Subalgebra.fg_def.mpr
      ⟨_, (((Set.finite_range b).insert _).insert _).insert _, rfl⟩
  obtain ⟨F,hF,hF'⟩ := exists_padic_specialization R

  -- Residual action
  refine ⟨F, hF, ?_⟩
  filter_upwards [Subtype.val_injective.tendsto_cofinite.eventually
    (hF'.and (primes_eventually_coprime hd.ne'))] with p hp j
  obtain ⟨w⟩ := hp.1 j
  let φ := PadicInt.toZMod.comp w
  obtain ⟨σ,hσ,hσ'⟩ := hopen p.val.val p.val.prop.pos
    (fun i => φ (b' i) / d) (Units.map φ c')
  have hk : L.kum _ σ = φ ∘ b' := by
    rw [hσ]
    exact funext fun i => by
      rw [Pi.smul_apply, nsmul_eq_mul, mul_div_cancel₀ _
        ((ZMod.isUnit_iff_coprime _ _).mpr hp.2.symm).ne_zero]
      rfl
  obtain ⟨g,hg,hg'⟩ := hρ p σ
  refine ⟨σ,g,hg,?_⟩
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker,
    ← aeval_glValues_map_int, hg', hk, hσ', ← map_pow, ← map_point, aeval_glValues_map_int]
  exact (hu.map φ).ne_zero

end OAI.NumberTheory.Transcendence.Exponential.Kummer
