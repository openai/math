module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CayleyMonodromy
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CayleyCoordinates
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.LevelFourCurveProof

/-!
# Integral Cayley monodromy at level four

Via IteratedPeriods OAI.NumberTheory.Transcendence.IteratedPeriods and PeriodRelations ElRet's calculation for a level-two
deck group (containing Γ(4)).
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Helm

open Matrix OAI.NumberTheory.Transcendence.IteratedPeriods OAI.NumberTheory.Transcendence.Schanuel
open scoped MatrixGroups
local notation "Sl" => SL(2, ℝ)
local notation "Γ" => CongruenceSubgroup.Gamma 4
local notation "e₀" => finTwoEquiv.symm
local notation "I" => Complex.I

namespace FourAux

lemma wire (γ : Γ) : Gaussian (wireRot γ.val) := by
  let d : EllipticReturn.Deck := ⟨_, SurfaceMetric.Level.subDeck γ.property⟩
  rw [viaWire, dimerFrameRepresentation_deck d]
  exact fun i j => ⟨_, rfl⟩

lemma integral {M : Two} (h : Gaussian M) : IntegerMatrix (realify M) := by
  suffices ∀ i j, ∃ z : ℤ, (z : ℝ) = realify M i j by
    choose t ht using this
    exact ⟨Matrix.of t, Matrix.ext ht⟩
  rintro ⟨i,a⟩ ⟨j,b⟩
  obtain ⟨c,hc⟩ := h i j
  cases a <;> cases b <;> simp [realify, ← hc]
  · exact ⟨c.re, by simp⟩
  · exact ⟨-c.im, by simp⟩
  · exact ⟨c.im, by simp⟩
  · exact ⟨c.re, by simp⟩

lemma c_eq : C = ((-2*I) • signature) * inverseDimerBasis.submatrix e₀ e₀ := by
  rw [Matrix.smul_mul]
  ext i j : 1
  cases i <;> cases j <;> simp [inverseDimerBasis, signature, C, twoByTwo, finTwoEquiv] <;>
    ring_nf <;> simp

def c' : Two := ((dimerBasisᵀ).submatrix e₀ e₀) * ((I/2) • signature)

lemma scalar_mul : I/2 * (-2*I) = 1 := by linear_combination - Complex.I_sq

lemma inverse : c' * C = 1 := by
  rw [c_eq, c', Matrix.mul_assoc, ← Matrix.mul_assoc ((I/2) • signature),
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, scalar_mul, one_smul, sig, Matrix.one_mul,
    submatrix_mul_equiv, transpose_dimerBasis_mul_inverse, submatrix_one_equiv]

lemma change_frame (g : Sl) : cConj g = signature * wireRot g * signature := by
  rw [cConj, inv_eq_left_inv inverse, c_eq, c', viaWire, dimerFrameRepresentation_apply]
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
    smul_smul, mul_comm (-2*I), scalar_mul, one_smul,
    Matrix.mul_assoc signature, ← Matrix.mul_assoc _ _ signature,
    Matrix.mul_assoc signature, reindex_apply, submatrix_mul_equiv, submatrix_mul_equiv]
  rfl

lemma via_sign {M : Two} (h : Gaussian M) : Gaussian (signature * M * signature) := by
  intro i j
  obtain ⟨a,r⟩ := h i j
  refine ⟨if i = j then a else -a, ?_⟩
  cases i <;> cases j <;> simp [signature, r]

lemma twice : Gaussian ((2 : ℂ) • C⁻¹) := by
  rw [inv_eq_left_inv inverse, c', ← Matrix.mul_smul, smul_smul,
    show 2 * (I/2) = I by ring, Matrix.mul_smul, dimerBasis_eq]
  intro i j
  let a := EllipticReturn.gI * EllipticReturn.basis (e₀ j) (e₀ i)
  refine ⟨if j then -a else a, ?_⟩
  cases j <;> simp [signature, a]

local notation "Q" => Bool × Bool

lemma labels (r : Rotation) : ∃ L : (Γ) →* Matrix (Q) (Q) ℤ,
    ∀ γ, (L γ).map Int.cast = labelRot γ.val := by
  have raw (γ : Γ) : IntegerMatrix (labelRot γ.val) := by
    rw [r.label_eq, wire_inv]
    apply integral
    have h := wire γ⁻¹
    rw [Subgroup.coe_inv, _root_.map_inv] at h
    exact fun i j => h j i
  choose L h using raw
  let e := (Int.castRingHom ℝ).mapMatrix (m := Q)
  change ∀ γ, e (L γ) = _ at h
  have inj : Function.Injective e := Matrix.map_injective Int.cast_injective
  exact ⟨{
    toFun := L
    map_one' := inj (by rw [h, e.map_one]; simp [r.label_one])
    map_mul' := fun a b => inj (by rw [h, e.map_mul, h, h]; simp [r.label_mul])
  }, h⟩

end FourAux

open FourAux in
public theorem Four.of_prerequisites (r : Rotation) : Four where
  toRotation := r
  standard_inv := by rw [inv_eq_left_inv inverse, inverse]
  twice := FourAux.twice
  change_frame := FourAux.change_frame
  signature_sq := sig
  standard γ := by
    rw [FourAux.change_frame]
    exact ⟨via_sign (wire γ), integral (via_sign (wire γ))⟩
  motion_basis γ := ⟨wire γ, integral (wire γ)⟩
  labels := FourAux.labels r

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Helm
