module

public import OAI.NumberTheory.Transcendence.MixedTate.OneGeometric
public import OAI.NumberTheory.Transcendence.MumfordTate.G.ArchTheorem
import OAI.NumberTheory.Transcendence.Groups.RSys.Match
import OAI.NumberTheory.Transcendence.Groups.Hodge.Action
import OAI.NumberTheory.Transcendence.Groups.Lie.Generate

/-!
# Velocities on archimedean geometric systems

Including transporting velocities via conjugation.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate

open Groups MumfordTate Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

theorem GeometricGeneric.assemblyStep [ArchTheorem] : GeometricGeneric :=
  ⟨fun h => {
    alg := h
    sum hx hy := .sum hx hy
    generic hx := (ArchTheorem.comparison h hx).generic
    exhausts hx := (ArchTheorem.comparison h hx).mhs.exhausts
  }⟩

theorem velocity_bridge [GeometricGeneric] [HComparisonTheorem]
    (σ : GalC) (D : CDer) :
    ∃ E : CDer, ∀ {n : Type} [DecidableEq n] [Fintype n]
      {X Y : HSys n}, HConjugate σ X Y →
      X.velocityR E =
      (X.P * (twist σ X.P)⁻¹).val * Y.velocityR D * ((X.P * (twist σ X.P)⁻¹)⁻¹).val := by
  refine (RSys.simultaneous_velocity
    (fun X a => ∃ Y, HConjugate σ X Y ∧
      a = ((X.bridge Y σ)⁻¹).val * Y.velocity D * (X.bridge Y σ).val) ?_ ?_).imp ?_
  · rintro n m _ _ _ _ X X' _ _ ⟨Y,h,rfl⟩ ⟨Y',h',rfl⟩
    refine ⟨_,h.sum h',?_⟩
    rw [RSys.sum_bridge, ← map_inv, glSum_val, glSum_val, RSys.velocity_sum]
    simp [fromBlocks_multiply]
  · rintro n _ _ X _ ⟨Y,h,rfl⟩
    apply (geometric_generic.generic h.fst).exists_velocity
    conv_rhs => arg 2; rw [← inv_inv (X.bridge Y σ)]
    refine conj_mem_lieOf_of_mapsTo (fun y hy => ?_)
      ((geometric_generic.generic h.snd).velocity_mem le_rfl D)
    apply (h.transport.conj _).mp
    simpa [mul_assoc]
  · intro E hE n _ _ X Y h
    rw [← X.dR_velocity, hE ⟨Y,h,rfl⟩, ← Y.dR_velocity]
    simp [RSys.dR, RSys.bridge, mul_assoc]

private lemma bridge_symbol {n : Type} [DecidableEq n] [Fintype n]
    {d : n → ℤ} {A : GL n ℂ} {x : ℂ} (h : TriDeg d x A.val) (hx : x ≠ 0)
    {M : Matrix n n ℂ} {k : ℤ} (hM : ShiftHomog d d k M) :
    (x ^ k)⁻¹ • shiftPart d d k (A.val * M * (A⁻¹).val) = M := by
  have hi := h.inv hx
  conv_lhs => arg 2; rw [show k = 0 + k + 0 by simp]
  rw [(h.ge.mul hM.ge).part_mul hi.ge, h.ge.part_mul hM.ge, h.part, hi.part, hM.part_eq]
  ext i j
  rw [Matrix.smul_apply, mul_diagonal, diagonal_mul, smul_eq_mul]
  by_cases e : d i - d j = k
  · rw [_root_.inv_zpow, mul_right_comm (x ^ d i), ← div_eq_mul_inv, ← zpow_sub₀ hx, e,
      inv_mul_cancel_left₀ (zpow_ne_zero _ hx)]
  · rw [hM e, mul_zero, zero_mul, mul_zero]

/-- Producing a pure upper-degree velocity at conjugate systems.
This derivation kills all short-system periods simultaneously. -/
theorem velocity_bridge_tate [GeometricGeneric] [HComparisonTheorem]
    (σ : GalC) {k : ℤ} (hk : k ≥ 2) (D : CDer) :
    ∃ E : CDer, shortField HGeometric ≤ E.constField ∧
      ∀ {n : Type} [DecidableEq n] [Fintype n] {p q : TMatrix n},
        p.deg = q.deg → HConjugate σ p.toSys q.toSys →
        p.toSys.velocityR E = shiftPart q.deg q.deg k (q.toSys.velocityR D) := by
  let x : ℂ := tatePeriod * σ tatePeriod⁻¹
  have hx : x ≠ 0 := mul_ne_zero tatePeriod_ne_zero
    ((map_ne_zero σ).mpr (inv_ne_zero tatePeriod_ne_zero))
  obtain ⟨D₁,h₁⟩ := WeightVelocity.exists_of_generic geometric_generic.toIsGeneric (-2*k) D
  obtain ⟨D₂,h₂⟩ := velocity_bridge σ D₁
  obtain ⟨D₃,h₃⟩ := WeightVelocity.exists_of_generic geometric_generic.toIsGeneric (-2*k) D₂
  refine ⟨(x ^ k)⁻¹ • D₃, fun z hz => ?_, ?_⟩
  · change (_ : ℂ) • D₃ z = 0
    rw [CDer.mem_constField.mp (h₃.short_le (by omega) hz), smul_zero]
  intro n _ _ p q hd h
  rw [map_smul, TMatrix.velocity_part_even (h₃ h.fst), h₂ h,
    TMatrix.velocity_part_even (h₁ h.snd), ← hd]
  refine bridge_symbol ?_ hx shiftHomog_shiftPart
  rw [← twist_inv]
  exact p.triangular.mul (p.triangular_inv.map σ.toRingHom)

end OAI.NumberTheory.Transcendence.MixedTate
