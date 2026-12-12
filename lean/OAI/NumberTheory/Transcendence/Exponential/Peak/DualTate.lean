module

public import OAI.NumberTheory.Transcendence.Exponential.Peak.Defs
public import OAI.NumberTheory.Transcendence.Curves.Integrals.Frame
public import OAI.NumberTheory.Transcendence.Groups.RSys.TateDefs
public import OAI.NumberTheory.Transcendence.Curves.Integrals.Line

import OAI.NumberTheory.Transcendence.Curves.GM.Galois
import OAI.NumberTheory.Transcendence.Groups.RSys.Generated

/-!
# Dual Tate preserves path generation

The Tate line itself is path-generated via the loops on Gm.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence

open Matrix Groups Drive

variable {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι]

namespace Drive.Vertex

def tate (K : IntermediateField ℚ ℂ) : Vertex K Unit where
  P := gl1.symm tatePeriodUnit
  gal := (gl1 (R := ZHat)).symm.toMonoidHom.comp (cycHat.comp (GK K).subtype)

@[simp] theorem tate_P : (tate K).P = gl1.symm tatePeriodUnit := rfl
@[simp] theorem tate_gal (σ : GK K) : (tate K).gal σ = gl1.symm (cycHat σ) := rfl

theorem dualTate_sys (V : Vertex K ι) (S : Set Nat.Primes) :
    V.dualTate.sys S = (V.sys S).dual.lineTwist ((tate K).sys S) := by
  refine RSys.ext (by simp) (funext fun i => ?_)
  simp [galC_apply, gl_map_smul, gl1_map, map_glDual]

end Drive.Vertex

namespace Curves

variable [CurveTopo] [Perfect] [FreeLine] [ProGalois]

open GM MatrixApprox PadicLogarithms Arith.Local

theorem pathGenerated_tate [NumberField K] (S : Set Nat.Primes) :
    PathGenerated ((Vertex.tate K).sys S) := by
  obtain ⟨F, -, -, -, hP, hT⟩ := exists_frame (LogData.zero K Unit) () (by simp)
  apply (tensorClosed_pathGenerated _ _).subquotient (F.pathGenerated 1 S)
  let f : Unit → Word Unit 1 := fun _ => letter
  refine .of_mono ?_ (minj_of_leftInverse (basisMap_left_inv
    (Function.injective_of_subsingleton f)))
  refine ⟨isRationalPoint_basisMap _, ?_, ?_⟩
  · have hd : ((Vertex.tate K).sys S).dR (F.sys 1 S) (basisMap ℂ f) = basisMap ℂ f := by
      rw [RSys.dR_eq_iff, mul_basisMap]
      ext w ⟨⟩
      rw [Matrix.mul_apply]
      cases w using casesWord <;>
        simp [PathFrame.sys, hP, matrix_apply, basisMap_apply, f, gl1_symm_val,
          show empty ≠ letter by decide]
    rw [hd]
    exact isRationalPoint_basisMap _
  · rintro ⟨p, σ⟩
    rw [mul_basisMap]
    ext w ⟨⟩
    have hw : ((F.vertex 1).gal σ).val w letter =
        if w = letter then (cycHat σ).val else 0 := by
      apply ZHat.eq_of_mod
      intro n hn
      change (GeneralLinearGroup.map (ZHat.mod n) _).val w letter = _
      rw [hT]
      cases w using casesWord <;> simp [mod_cycHat, show empty ≠ letter by decide]
    simp [PathFrame.sys, Matrix.mul_apply, basisMap_apply, Vertex.galC_apply, f,
      gl1_symm_val, hw, apply_ite]
    split <;> (intro; contradiction)

theorem PathGenerated.dualTate [NumberField K] {V : Vertex K ι} {S : Set Nat.Primes}
    (h : PathGenerated (V.sys S)) : PathGenerated (V.dualTate.sys S) := by
  rw [Vertex.dualTate_sys, RSys.lineTwist_eq_tens]
  have t := tensorClosed_pathGenerated K S
  exact t.reindex (t.tens (t.dual h) (pathGenerated_tate S)) _

theorem PotentialPathGenerated.dualTate {V : Vertex K ι} {S : Set Nat.Primes}
    (h : PotentialPathGenerated (V.sys S)) :
    PotentialPathGenerated (V.dualTate.sys S) := by
  obtain ⟨L, _, h, hv⟩ := h
  exact ⟨L, inferInstance, h, PathGenerated.dualTate (V := V.baseChange h) hv⟩

end Curves

end OAI.NumberTheory.Transcendence
