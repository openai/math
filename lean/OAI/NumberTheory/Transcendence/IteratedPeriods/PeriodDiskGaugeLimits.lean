module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.FlagLimits
public import OAI.NumberTheory.Transcendence.IteratedPeriods.PeriodDiskLimits
import OAI.NumberTheory.Transcendence.Shared.Matrix.Exp

/-! # Limits and invariant vectors of polarized period disks -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy

open Filter Matrix MumfordTate.Spec
open NormedSpace (exp)
open scoped Matrix.Norms.Operator Topology

variable {n : Type} [DecidableEq n] [Fintype n]
  {B : Pairing n} {m : ℤ} {T : Mat n} {f : ℂ → Fil n} {r : ℝ}

lemma PeriodDiskLimit.convergesByGauges (l : PeriodDiskLimit B m T) (h : IsPolarizedPeriodDisk B m T r f) :
    ConvergesByGauges (comap Complex.im atTop) (fun z => push (exp (-z • logarithm T)) (f z)) (l.F f) := by
  obtain ⟨_,hd,e⟩ := l.extend h
  exact e.convergesByGauges hd.pos

lemma IsPolarizedPeriodDisk.isRationalPoint_logarithm (h : IsPolarizedPeriodDisk B m T r f) :
    Groups.IsRationalPoint ℚ (logarithm T) := by
  apply logarithm_rational
  obtain ⟨M,rfl⟩ := h.integral
  intro σ _
  ext i j
  exact map_intCast σ _

lemma exp_smul_logarithm_mulVec_of_mul_eq {k : Type} [Fintype k] {J : Matrix n k ℂ}
    (q : IsQuasiUnipotent T) (h : T * J = J) (x : k → ℂ) (z : ℂ) :
    exp (z • logarithm T) *ᵥ J *ᵥ x = J *ᵥ x := by
  classical
  apply MExp.exp_mulVec_eq
  rw [smul_mulVec, mulVec_mulVec, ← logarithm_intertwine (f := J) one_quasi q (by simp [h]),
    logarithm_one, Matrix.mul_zero, zero_mulVec, smul_zero]

end OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy
