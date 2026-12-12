module

public import OAI.NumberTheory.Transcendence.Modularity.EC.Tate
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Tate equation

Tate's family of Weierstrass equations at the cusp.

`TateCurveTheory` (internal assembly node) packages the torsion
description we need, purely via maps out of the formal parameter
ring.
-/

@[expose] public section
noncomputable section

open PowerSeries ArithmeticFunction WeierstrassCurve

namespace OAI.NumberTheory.Transcendence.Modularity.EC

namespace TateCurve

def A : ℤ⟦X⟧ := PowerSeries.mk fun n => -5 * sigma 3 n

def B : ℤ⟦X⟧ := PowerSeries.mk fun n => -((5 * sigma 3 n + 7 * sigma 5 n : ℤ) / 12)

def W : WeierstrassCurve ℤ⟦X⟧ := ⟨1,0,0,A,B⟩

@[simp] lemma constant_A : constantCoeff A = 0 := by simp [A]
@[simp] lemma constant_B : constantCoeff B = 0 := by simp [B]
@[simp] lemma coeff_one_A : coeff 1 A = -5 := by simp [A]
@[simp] lemma coeff_one_B : coeff 1 B = -1 := by norm_num [B]

lemma special {R : Type} [CommRing R] (i : ℤ⟦X⟧ →+* R) (hi : i X = 0) :
    W.map i = ⟨1,0,0,0,0⟩ := by
  obtain ⟨_,ea⟩ := X_dvd_iff.mpr constant_A
  obtain ⟨_,eb⟩ := X_dvd_iff.mpr constant_B
  ext <;> simp [W,ea,eb,hi]

lemma c4 : W.c₄ = 1 - 48 * A := by simp [W,c₄,b₂,b₄]; ring
lemma c6 : W.c₆ = -1 + 72 * A - 864 * B := by simp [W,c₆,b₂,b₄,b₆]; ring

@[simp] lemma constant_c4 : constantCoeff W.c₄ = 1 := by simp [c4]

lemma unit_c4 : IsUnit W.c₄ :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)

lemma delta : W.Δ = -B + A*A - 64*(A*A)*A - 432*(B*B) + 72*A*B := by
  simp [W,Δ,b₂,b₄,b₆,b₈]; ring

@[simp] lemma constant_delta : constantCoeff W.Δ = 0 := by simp [delta]

private lemma lin (x y : ℤ⟦X⟧) :
    coeff 1 (x*y) = constantCoeff x * coeff 1 y + coeff 1 x * constantCoeff y := by
  simp [coeff_mul,Finset.Nat.antidiagonal_succ]

@[simp] lemma coeff_one_delta : coeff 1 W.Δ = 1 := by simp [delta,lin]


lemma delta_eq : ∃ u : ℤ⟦X⟧ˣ, W.Δ = X * u.val := by
  obtain ⟨y,e⟩ := X_dvd_iff.mpr constant_delta
  have h := coeff_one_delta
  rw [e,lin] at h; simp at h
  have hu := PowerSeries.isUnit_iff_constantCoeff.mpr (show IsUnit (constantCoeff y) by rw [h]; simp)
  exact ⟨hu.unit,e⟩

def jInv := W.Δ * ↑((unit_c4.pow 3).unit⁻¹)

@[simp] lemma constant_jInv : constantCoeff jInv = 0 := by simp [jInv]

lemma jInv_mul : jInv * W.c₄ ^ 3 = W.Δ := by
  exact Units.inv_mul_cancel_right _ _

@[simp] lemma coeff_one_jInv : coeff 1 jInv = 1 := by
  have h := coeff_one_delta
  rw [← jInv_mul,lin] at h
  simpa using h

variable {R S : Type} [CommRing R] [CommRing S] (i : ℤ⟦X⟧ →+* R) (hi : IsUnit (i X))

lemma elliptic (h : IsUnit (i X)) : (W.map i).IsElliptic := by
  obtain ⟨u,e⟩ := delta_eq
  exact ⟨by rw [map_Δ,e,map_mul]; exact h.mul (u.isUnit.map _)⟩

def curve (h : IsUnit (i X)) : EC R :=
  have := elliptic i h
  ⟨W.map i⟩

lemma map_curve (j : R →+* S) :
    (curve i hi).map j = curve (j.comp i) (hi.map j) := rfl

lemma map_curve_eq (g : R →+* R) (hg : g.comp i = i) : (curve i hi).map g = curve i hi := by
  apply coe_injective
  rw [map_curve]
  exact congrArg W.map hg

lemma j_mul : (curve i hi).j * i jInv = 1 := by
  rw [WeierstrassCurve.j,mul_assoc,mul_comm _ (i _),Units.inv_mul_eq_iff_eq_mul,mul_one,coe_Δ']
  change i _ * (W.map i).c₄ ^ 3 = (W.map i).Δ
  rw [map_c₄,map_Δ,← map_pow,← map_mul,jInv_mul]

end TateCurve

open TateCurve

/-- Description of torsion at the cusp via specializations of the Tate family. -/
class TateCurveTheory : Prop where
  basis {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (i : ℤ⟦X⟧ →+* K) (hi : IsUnit (i X)) (n : ℕ) [NeZero n]
    {ζ s : K} (hz : IsPrimitiveRoot ζ n) (hs : s ^ n = i X) :
    ∃ b : Module.Basis (Fin 2) (ZMod n) ((curve i hi).torsion n),
    ∀ g : K →+* K, ∀ (hg : g.comp i = i) (a c : ℕ),
      g ζ = ζ ^ a → g s = ζ ^ c * s →
      (b 0).val.mapTo g (map_curve_eq i hi g hg) = a • (b 0).val ∧
      (b 1).val.mapTo g (map_curve_eq i hi g hg) = (b 1).val + c • (b 0).val

end OAI.NumberTheory.Transcendence.Modularity.EC
