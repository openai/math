module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FieldOver.Field
public import OAI.ArithmeticGeometry.Langlands.CpUnram
public import OAI.NumberTheory.Langlands.Tilt.TiltClosed
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Setting
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Tune.Change
import OAI.NumberTheory.Langlands.Tilt.CpDense

/-!
# Coordinates in the tilt for sampling

The field data for the marking convention (cf. also `FieldSetup.Scope.Setting` for uses at a number
field) and the coordinate flexibility to fix trait units in the scale regime.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Tune

open ArithmeticGeometry.Langlands

open Wall

/-- Ground at the tilt residue field with arbitrary factor data. -/
abbrev tiltGround (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n)
    (E : Type) [Fintype E] [DecidableEq E] (σ : Equiv.Perm E) : Ground where
  p := p
  k := resField (Tilt p (Cp p))
  algClosed := by infer_instance
  periodic := CpUnram.periodic p
  n := n
  npos := hn
  E := E
  σ := σ

variable (G : Ground)
local notation "T" => Tilt G.p (Cp G.p)

private lemma residue_approx (e : G.k ≃+* resField T) (y : unitBall T) :
    ‖y - CpUnram.resLift _ (e (e.symm (unitBall.residue T y)))‖ < 1 := by
  rw [← unitBall.residue_eq_zero, map_sub, CpUnram.residue_resLift, RingEquiv.apply_symm_apply,
    sub_self]

abbrev tiltField (e : G.k ≃+* resField T) : FieldOver G where
  K := T
  sep := by exact FieldSetup.Scope.tilt_separable ⟨G.p, Fact.out⟩
  alg := (((unitBall T).subtype.comp (CpUnram.resLift _)).comp e).toAlgebra
  value {x} hx := by
    rw [← Tilt.norm_sharp]
    exact FieldSetup.Scope.cp_value (p := ⟨G.p, Fact.out⟩) (norm_ne_zero_iff.mp
      (by rw [Tilt.norm_sharp]; exact norm_ne_zero_iff.mpr hx))
  approx x hx := by exact ⟨_, residue_approx G e ⟨x,hx⟩⟩
  scale := Tilt.scale _
  norm_scale := Tilt.norm_scale _
  scale_add := Tilt.scale_add _

lemma residue (e : G.k ≃+* resField T) (y : unitBall T) :
    (tiltField G e).residue y = e.symm (unitBall.residue T y) :=
  ((tiltField G e).residue_eq).mpr (residue_approx G e y)

lemma tiltGround_k (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n)
    (E : Type) [Fintype E] [DecidableEq E] (σ : Equiv.Perm E) :
    (tiltGround p n hn E σ).k = resField (Tilt p (Cp p)) := rfl

private lemma gen (e : G.k ≃+* resField T) :
    letI := (tiltField G e).alg
    ∃ x : T, Generates G.k x := by
  let := (tiltField G e).alg
  refine ⟨(Tilt.pFlat G.p).val, ?_⟩
  refine Full.mono (Tilt.dense_algebraic_pFlat _) ?_
  rw [Subfield.closure_le]
  exact Set.singleton_subset_iff.mpr (IntermediateField.mem_adjoin_simple_self _ _)

private lemma flex {G : Ground} (F : FieldOver G) (g : ∃ x : F.K, Generates G.k x)
    {s t : F.K} {ε : ℝ} (hs : ‖s‖ ∈ Set.Ioo 0 1) (ht : ‖t‖ ∈ Set.Ioo 0 1) (he : 0 < ε) :
    ∃ σ : F.K ≃ₐ[G.k] F.K, (∀ x, ‖σ x‖ = ‖x‖ ^ (Real.log ‖t‖ / Real.log ‖s‖)) ∧ dist (σ s) t < ε := by
  have fl : Flat G.k F.K := fun _ => F.norm_constant
  have a := Real.log_neg hs.1 hs.2
  refine change_scale fl fl g g hs ht (div_pos_of_neg_of_neg (Real.log_neg ht.1 ht.2) a) ?_ he
  rw [Real.rpow_def_of_pos hs.1, mul_div_cancel₀ _ a.ne, Real.exp_log ht.1]

theorem tilt_change_scale (e : G.k ≃+* resField T) {s t : T} {ε : ℝ}
    (hs : ‖s‖ ∈ Set.Ioo 0 1) (ht : ‖t‖ ∈ Set.Ioo 0 1) (he : 0 < ε) :
    letI := (tiltField G e).alg
    ∃ σ : T ≃ₐ[G.k] T,
      (∀ x, ‖σ x‖ = ‖x‖ ^ (Real.log ‖t‖ / Real.log ‖s‖)) ∧ dist (σ s) t < ε :=
  flex (tiltField G e) (gen G e) hs ht he

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Tune
