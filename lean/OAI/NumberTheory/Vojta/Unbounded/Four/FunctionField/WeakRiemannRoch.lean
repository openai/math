module

public import OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.RiemannSpace
import Mathlib.Algebra.Polynomial.Basis

/-!
# Weak Riemann-Roch

The deficiency is bounded on a sequence of divisors with dimensions
going to infinity (use a field basis and powers of a parameter).
Thus it is bounded everywhere by monotonicity also under adding
divisors with a section. This gives the genus; then every sufficiently
high degree divisor attains this maximum deficiency.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four

namespace FunctionField

open IntermediateField Module

variable {F : Type} [Field F] [Algebra K F]

private theorem lin_pow {x : F} (hx : Nonconstant x) :
    LinearIndependent K (fun n : ℕ => x ^ n) := by
  have := (Polynomial.basisMonomials K).linearIndependent.map'
    (Polynomial.aeval x).toLinearMap
    (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp hx.transcendental))
  simpa [Function.comp_def, Polynomial.coe_basisMonomials] using this

variable [DivisorTheory] [IsCurve F]

private theorem sequence {x : F} (hx : Nonconstant x) :
    ∃ D : Divisor F, ∀ n : ℕ, n * fdeg x ≤ ell (n • poles x + D) := by
  have := hx.finite
  let d := finrank K⟮x⟯ F
  let b : Basis (Fin d) K⟮x⟯ F := finBasis K⟮x⟯ F
  let D := ∑ j, poles (b j)
  refine ⟨D, fun n => ?_⟩
  let y : K⟮x⟯ := ⟨x, mem_adjoin_simple_self K x⟩
  have hy : Nonconstant y := (nonconstant_map_iff K⟮x⟯.val).mp hx
  let v (i : Fin n) := y ^ (i : ℕ)
  have hv : LinearIndependent K v := (lin_pow hy).comp _ Fin.val_injective
  let S := space (n • poles x + D)
  have mem (i : Fin n) (j : Fin d) : v i • b j ∈ S := by
    unfold S
    rw [Algebra.smul_def]
    unfold v
    rw [map_pow]
    apply mul_mem_space
    · change x ^ (i : ℕ) ∈ space (n • poles x)
      rw [mem_space_poles (nsmul_nonneg (poles_nonneg _) _), poles_pow]
      exact nsmul_le_nsmul_left (poles_nonneg _) i.isLt.le
    · have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => poles_nonneg _
      rw [mem_space_poles hD]
      exact Finset.single_le_sum (fun k _ => poles_nonneg (b k)) (Finset.mem_univ j)
  let w (ij : Fin n × Fin d) : S := ⟨_, mem ij.1 ij.2⟩
  have hw : LinearIndependent K w :=
    .of_comp S.subtype (linearIndependent_smul hv b.linearIndependent)
  rw [hx.fdeg_eq]
  simpa only [Fintype.card_prod, d, S, ell, Fintype.card_fin] using hw.fintype_card_le_finrank

private def defect (D : Divisor F) : ℤ := deg D + 1 - ell D

private theorem mono : Monotone (defect (F := F)) := by
  intro D E h
  have := deficiency_mono h
  unfold defect
  omega

private theorem defect_le {D E : Divisor F} (h : 0 < ell (E - D)) :
    defect D ≤ defect E := by
  obtain ⟨x, -, hx⟩ := ell_pos_iff_effective.mp h
  rw [← add_sub_assoc, sub_nonneg] at hx
  simpa [defect, ell_divs_add] using mono hx

variable (F)

private theorem bounded : ∃ c : ℤ, ∀ D : Divisor F, defect D ≤ c := by
  obtain ⟨x, hx⟩ := exists_nonconstant F
  obtain ⟨G, hG⟩ := sequence hx
  refine ⟨deg G + 1, fun D => (mono (show D ≤ D ⊔ 0 from le_sup_left)).trans ?_⟩
  let H := D ⊔ 0
  obtain ⟨n, hn⟩ := exists_nat_gt (deg H)
  let E := n • poles x + G
  have hE : (n : ℤ) * fdeg x ≤ (ell E : ℤ) := by exact_mod_cast hG n
  have hEH : 0 < ell (E - H) := by
    have := deficiency_mono (sub_le_self E (show 0 ≤ H from le_sup_right))
    rw [map_sub] at this
    have : (n : ℤ) ≤ n * (fdeg x : ℤ) := by
      exact_mod_cast Nat.le_mul_of_pos_right _ hx.fdeg_pos
    omega
  refine (defect_le hEH).trans ?_
  have : deg E = (n : ℤ) * fdeg x + deg G := by
    rw [show E = _ + _ from rfl, map_add, map_nsmul, deg_poles, nsmul_eq_mul]
  unfold defect
  omega

private theorem attained : (∃ D : Divisor F, defect D = genus F) ∧
    (∀ D : Divisor F, defect D ≤ genus F) := by
  obtain ⟨c, hc⟩ := bounded F
  obtain ⟨_, ⟨D, rfl⟩, hm⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ E : Divisor F, defect E = z)
    ⟨c, by rintro _ ⟨E, rfl⟩; exact hc E⟩ ⟨_, 0, rfl⟩
  have max (E : Divisor F) := hm _ ⟨E, rfl⟩
  have h (E : Divisor F) := Int.toNat_le_toNat (max E)
  have hg : genus F = (defect D).toNat := by
    change (⨆ E : Divisor F, (defect E).toNat) = _
    exact le_antisymm (ciSup_le h)
      (le_ciSup ⟨_, by rintro _ ⟨E, rfl⟩; exact h E⟩ D)
  have h0 : 0 ≤ defect D := by simpa [defect] using max 0
  rw [hg, Int.toNat_of_nonneg h0]
  exact ⟨⟨D, rfl⟩, max⟩

private theorem high :
    ∃ n : ℤ, ∀ E : Divisor F, n ≤ deg E →
      (ell E : ℤ) = deg E + 1 - genus F := by
  obtain ⟨⟨D, hD⟩, max⟩ := attained F
  refine ⟨genus F + deg D, fun E hE => ?_⟩
  have h : 0 < ell (E - D) := by
    have := max (E - D)
    rw [defect, map_sub] at this
    omega
  have he := le_antisymm (max E) (hD.ge.trans (defect_le h))
  unfold defect at he
  omega

public theorem weakRR : RiemannRochBounds where
  toDivisorTheory := inferInstance
  rr_lower {L} _ _ _ D := by
    have := (attained L).2 D
    unfold defect at this
    omega
  rr_high L _ _ _ := high L

end FunctionField

end OAI.NumberTheory.Vojta.Unbounded.Four
