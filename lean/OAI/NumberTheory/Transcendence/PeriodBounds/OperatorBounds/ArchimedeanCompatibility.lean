module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.SubfieldMatrices
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.SingularValues

/-!
# Archimedean compatibility of AdmissibleGate with MatrixIso

Uses the phase gates from PeriodRelations MatrixIso.Keys.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Filter Topology
open Matrix

variable {ι : Type}

abbrev ChargeScale.climate (b : ChargeScale ι) : ThermalScale ι :=
  ⟨b.U, b.t, b.eps, b.eps_pos, b.eps_zero, b.t_le, b.t_pos⟩

abbrev Safe.post {m : ValuedScale ι} (X : Safe m) : ThermalReg m.climate := ⟨X.toReg⟩

namespace AdmissibleGate

variable {b : ChargeScale ι}

section
variable {X Y : Reg ι}

lemma ok_ofDoor {M N} (h : MatrixIso.OK b.U b.t X Y M N) : OK b.arch X Y M N := by
  induction h with
  | tight f g h k => exact .tight f g (tight_arch.mpr h) (tight_arch.mpr k)
  | @diag X s h =>
    let z : ∀ i, X i → ℂ := fun i j => Real.exp (s i j / b.t i)
    have hs : score b.arch X z = s := by
      funext i j
      change b.t i * Real.log ‖(Real.exp _ : ℂ)‖ = _
      rw [Complex.norm_of_nonneg (Real.exp_pos _).le, Real.log_exp, mul_div_cancel₀ _ (b.t_pos i).ne']
    have e := OK.dial (m := b.arch) z (by simp [z]) (hs.symm ▸ h)
    convert e using 1
    · rfl
    funext i
    rw [MatrixIso.expDiag]
    congr 1
    funext j
    simp only [Pi.neg_apply, neg_div, Real.exp_neg, Complex.ofReal_inv, z, Pi.inv_apply]
  | seq _ _ a d => exact a.seq d

open OAI.NumberTheory.Transcendence.Schanuel.Circuit in
lemma ok_toDoor {M N} (h : OK b.arch X Y M N) : MatrixIso.OK b.U b.t X Y M N := by
  induction h with
  | tight f g h k => exact .tight f g (tight_arch.mp h) (tight_arch.mp k)
  | @dial X z hz h =>
    let r : ∀ i, X i → ℂ := fun i j => z i j / ‖z i j‖
    let R := X.post b.climate
    let d := MatrixIso.phase R r (by simp [r, hz]) ⨟ MatrixIso.dial R h
    have e : d.mat = fun i => diagonal (z i) := by
      funext i
      unfold d
      rw [MatrixIso.mat_seq, MatrixIso.mat_phase, MatrixIso.mat_dial, MatrixIso.expDiag,
        diagonal_mul_diagonal]
      congr 1
      funext j
      change (Real.exp (b.t i * Real.log ‖z i j‖ / b.t i) : ℂ) * _ = _
      have hj := norm_pos_iff.mpr (hz i j)
      rw [mul_div_cancel_left₀ _ (b.t_pos i).ne', Real.exp_log hj]
      exact mul_div_cancel₀ _ (by exact_mod_cast hj.ne')
    have ee : d.back = fun i => diagonal (z i)⁻¹ := by
      funext i
      refine left_inv_eq_right_inv (d.backward i) ?_
      rw [e, diagonal_mul_diagonal]; simp [hz]
    rw [← ee, ← e]
    exact d.ok
  | seq _ _ a d => exact a.seq d
  | par _ _ a d => exact a.par d (fun i => (b.t_pos i).le)

end

variable {X Y : Safe b.arch}

abbrev ofDoor (d : MatrixIso X.post Y.post) : AdmissibleGate X Y :=
  ⟨_, _, ok_ofDoor d.ok, .top, .top⟩

abbrev toDoor (d : AdmissibleGate X Y) : MatrixIso X.post Y.post :=
  ⟨_, _, ok_toDoor d.ok⟩

@[simp] lemma mat_ofDoor (d : MatrixIso X.post Y.post) : (ofDoor d).mat = d.mat := rfl
@[simp] lemma mat_toDoor (d : AdmissibleGate X Y) : d.toDoor.mat = d.mat := rfl

@[simp] lemma toDoor_ofDoor (d : MatrixIso X.post Y.post) : (ofDoor d).toDoor = d := rfl
@[simp] lemma ofDoor_toDoor (d : AdmissibleGate X Y) : ofDoor d.toDoor = d := rfl

end AdmissibleGate
end OAI.NumberTheory.Transcendence.PeriodBounds
