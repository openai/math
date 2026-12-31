module

public import OAI.NumberTheory.Langlands.EulerBridge
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.WeakRec.Weak
import OAI.NumberTheory.Langlands.Param.Artin
import OAI.NumberTheory.Langlands.Param.TimeUnitary

/-! Integrality for Euler conductor via passage to the actual local Weil groups. -/

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open _root_.NumberField

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F]

section
variable [HasLoc K] [HasCoeff K] [WeakRec K]
variable (v : FinPlace F)

include K

open WeilDegree

private theorem artin_sp_zero (A : Param (LocalWeil v.Comp)) (ha : A.Simple) :
    ∃ n : ℕ, (A.sp 0).artin = n := by
  obtain ⟨B,x,hb,hu,rfl⟩ := ha.exists_unitary
  rw [← Param.twist_sp, Param.artin_twist]
  obtain ⟨r, _, h⟩ := WeakRec.finite (K := K) (.of (algebraMap ℚ F)) v
  obtain ⟨σ,hσ⟩ := r.equiv.surjective (B.irrep hu hb)
  specialize h σ
  rw [hσ, Param.toParam_irrep] at h
  generalize FiniteRS.pairConductor σ.toIrr _ = z at h
  have pos : (0 : ℝ) ≤ z := h ▸ (B.sp 0).artin_nonneg
  refine ⟨z.toNat, ?_⟩
  rw [h]
  exact_mod_cast (Int.toNat_of_nonneg (show 0 ≤ z by exact_mod_cast pos)).symm

private theorem artin_nat (P : Param (LocalWeil v.Comp × SU2)) :
    ∃ n : ℕ, P.artin = n := by
  induction P using Param.sp_induction with
  | zero => exact ⟨0, by simp⟩
  | sp A h ha =>
    obtain ⟨n,hn⟩ := artin_sp_zero K v A ha
    refine ⟨(h+1) * n + h * A.fixedDim (inertia _), ?_⟩
    push_cast
    rw [← hn, Param.artin_sp_zero, Param.artin_sp]
    ring
  | add X Y hx hy =>
    obtain ⟨m,hm⟩ := hx
    obtain ⟨n,hn⟩ := hy
    exact ⟨m+n, by simp [hm, hn]⟩

end

private def LogNat (x : ℝ) : Prop := ∃ n : ℕ, Real.exp x = n

private theorem LogNat.add (x y : ℝ) : LogNat x → LogNat y → LogNat (x + y) := by
  rintro ⟨m,hm⟩ ⟨n,hn⟩
  exact ⟨m*n, by rw [Real.exp_add, hm, hn, Nat.cast_mul]⟩

public theorem conductor_nat [Stabilizers K] [FullLocal K]
    [FullLocalBasic K] [FullLocalRam K] [GenuineWeil K]
    [HasCoeff K] [WeakRec K] {ι : ClosureHom ℚ F} (E : Param (ZF K ι)) :
    ∃ n : ℕ, E.fullEuler.conductor = n := by
  rw [E.fullEuler_eq_locFamily]
  let P := E.locFamily
  change LogNat P.logConductor
  apply LogNat.add
  · refine ⟨(discr F).natAbs ^ P.dim, ?_⟩
    rw [Real.exp_nat_mul, Real.exp_log]
    · simp
    · exact abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  · refine finsum_induction _ ⟨1, by simp⟩ LogNat.add fun v => ?_
    obtain ⟨n,hn⟩ := artin_nat K v (P.finite v)
    refine ⟨v.q ^ n, ?_⟩
    rw [hn, Real.exp_nat_mul, FinPlace.logNorm, Real.exp_log, Nat.cast_pow]
    exact_mod_cast v.q_pos

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
