module

public import OAI.NumberTheory.Transcendence.MixedTate.TMatrix.Align
public import OAI.NumberTheory.Transcendence.Groups.Velocity.Weight
public import OAI.NumberTheory.Transcendence.Groups.RSys.Period

/-!
# Velocity formulas on Tate triangular comparison matrices
-/

@[expose] public section
noncomputable section

open Matrix

namespace OAI.NumberTheory.Transcendence.MixedTate.TMatrix

open Groups

variable {n : Type} [DecidableEq n] [Fintype n] (p : TMatrix n)

theorem vec_hodge (i : n) :
    p.vec i ∈ p.toSys.hodgePiece id (-p.deg i, -p.deg i) := by
  refine RSys.mem_hodgePiece.mpr fun t => ?_
  rw [vec, id_eq, toSys_T, Units.val_mul]
  change ((_ * _) * (p.P⁻¹).val).col i = _
  rw [mul_assoc,
    Units.mul_inv, mul_one, Units.val_mul, gradeUnit_val]
  ext k
  change (_ * _ : Matrix n n ℂ) _ _ = _
  rw [mul_diagonal, Pi.smul_apply, smul_eq_mul, mul_comm, hodgeChar_apply]
  simp [mul_zpow, mul_comm]

theorem exhausts : p.toSys.Exhausts id := by
  apply top_unique
  intro x _
  have e : x = ∑ i, (p.P.val *ᵥ x) i • p.vec i := by
    conv_lhs =>
      rw [← one_mulVec x, ← p.P.inv_mul, ← mulVec_mulVec]
    rw [mulVec_eq_sum]
    exact Finset.sum_congr rfl fun i _ => funext fun _ => mul_comm _ _
  rw [e]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem _ (p.vec_hodge i))

theorem wtInf_eq :
    p.toSys.wtInf id =
    (p.P⁻¹).val * diagonal (fun i => ((-2 * p.deg i : ℤ) : ℂ)) * p.P.val := by
  have e : p.toSys.wtInf id * (p.P⁻¹).val =
      (p.P⁻¹).val * diagonal (fun i => ((-2 * p.deg i : ℤ) : ℂ)) := by
    ext i j
    rw [mul_diagonal]
    change (p.toSys.wtInf id *ᵥ p.vec j) i = _
    rw [RSys.wtInf_piece p.exhausts (p.vec_hodge j), Pi.smul_apply, smul_eq_mul,
      mul_comm, show -2 * p.deg j = -p.deg j + -p.deg j by omega]
    rfl
  rw [← e, mul_assoc, Units.inv_mul, mul_one]

theorem wtInf_dR :
    p.dR p (p.toSys.wtInf id) = diagonal (fun i => ((-2 * p.deg i : ℤ) : ℂ)) := by
  rw [dR_eq, wtInf_eq, ← mul_assoc, ← mul_assoc,
    Units.mul_inv, one_mul, mul_assoc, Units.mul_inv, mul_one]

theorem wtAct_dR (t : ℂˣ) (A : Matrix n n ℂ) (i j) :
    p.dR p (p.toSys.wtAct id t A) i j =
      (t : ℂ) ^ (-2 * (p.deg i - p.deg j)) * p.dR p A i j := by
  rw [RSys.wtAct, ← p.exhausts.inv, id_eq, id_eq, dR_mul_T, dR_T_mul,
    gradeUnit_val, gradeUnit_val, mul_diagonal, diagonal_mul, mul_right_comm]
  congr 1
  rw [mul_sub, zpow_sub₀ t.ne_zero, _root_.zpow_mul, _root_.zpow_mul]
  simp [zpow_ofNat, sq, mul_zpow, div_eq_mul_inv]

variable {p}
variable {w : ℤ} {D E : CDer}

theorem velocity_part (h : p.toSys.VelocityPart id w D E) (i j) :
    p.toSys.velocityR E i j =
      if -2 * (p.deg i - p.deg j) = w then p.toSys.velocityR D i j else 0 := by
  rw [h.dR]
  conv_lhs =>
    arg 2
    ext t
    change p.dR p (p.toSys.wtAct id t _) i j
    rw [wtAct_dR]
  rw [RSys.wtCoeff_monomial, ← RSys.dR_velocity]

theorem velocity_part_even {k : ℤ} (h : p.toSys.VelocityPart id (-2 * k) D E) :
    p.toSys.velocityR E =
      shiftPart p.deg p.deg k (p.toSys.velocityR D) := by
  ext i j
  rw [velocity_part h, shiftPart_apply]
  congr 1
  exact propext (by omega)

theorem velocity_part_odd (h : p.toSys.VelocityPart id w D E) (hw : Odd w) :
    matrixField qbar p.P ≤ E.constField := by
  rw [← toSys_P, ← RSys.velocityR_zero_iff]
  ext i j
  rw [velocity_part h, ite_eq_right (by obtain ⟨_,_⟩ := hw; omega)]
  rfl

end OAI.NumberTheory.Transcendence.MixedTate.TMatrix

namespace OAI.NumberTheory.Transcendence.MixedTate

open Groups RSys

/-- Field of periods of systems of weights in any interval of width two. -/
def ShortSystem (p : RSys.Pred qbar HT) : RSys.Pred qbar HT :=
  fun _ _ _ X => p X ∧ ∃ lo : ℤ, X.W id (lo - 1) = ⊥ ∧ X.W id (lo + 2) = ⊤

abbrev shortField (p : RSys.Pred qbar HT) : IntermediateField qbar ℂ :=
  (ShortSystem p).periodField

def TateShaped (p : RSys.Pred qbar HT) : RSys.Pred qbar HT :=
  fun n _ _ X => p X ∧ ∃ T : TMatrix n, T.toSys = X

abbrev tateShapedField (p : RSys.Pred qbar HT) : IntermediateField qbar ℂ :=
  (TateShaped p).periodField

/-- `E` induces the weight w part of `D` on all p systems. -/
def WeightVelocity (p : RSys.Pred qbar HT) (w : ℤ) (D E : CDer) : Prop :=
  ∀ {n : Type} [DecidableEq n] [Fintype n] {X : HSys n},
    p X → X.VelocityPart id w D E

namespace WeightVelocity

variable {p : RSys.Pred qbar HT} {w : ℤ} {D E : CDer}

theorem exists_of_generic (hp : p.IsGeneric) (w : ℤ) (D : CDer) :
    ∃ E, WeightVelocity p w D E :=
  hp.velocity_part id w D

theorem short_le (h : WeightVelocity p w D E) (hw : w < -2) :
    shortField p ≤ E.constField := by
  rw [shortField, Pred.periodField_le_iff]
  rintro n _ _ X ⟨hx, lo, hl, hh⟩
  exact (X.velocity_zero_iff E).mp ((h hx).zero_low hl hh (by omega))

theorem shaped_le (h : WeightVelocity p w D E) (hw : Odd w) :
    tateShapedField p ≤ E.constField := by
  rw [tateShapedField, Pred.periodField_le_iff]
  rintro n _ _ _ ⟨hx, T, rfl⟩
  exact TMatrix.velocity_part_odd (h hx) hw

end WeightVelocity

end OAI.NumberTheory.Transcendence.MixedTate
