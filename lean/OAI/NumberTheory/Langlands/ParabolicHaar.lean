module

public import OAI.NumberTheory.Langlands.SD
public import OAI.NumberTheory.Langlands.UnipScale
import OAI.NumberTheory.Langlands.Unimodular
import OAI.NumberTheory.Langlands.HaarPi
import OAI.NumberTheory.Langlands.ModularCharacter

/-!
# Parabolic Haar measure and modular character

Valid for local fields or adeles. See `MGL.borelHaar` for direct Borel coordinates.
-/

@[expose] public section

noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace OAI.NumberTheory.Langlands

variable {n : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)
  {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

namespace Blocks

open MGL


/-- Semidirect structure on parabolic. -/
def parabolicSD : SD (s.unipotent R) (∀ i, MGL (s.size i) R) (s.parabolic R) where
  i := Subgroup.inclusion s.unipotent_le_parabolic
  j := s.blockP
  equiv := s.parabolicHomeomorph.symm
  eq_mul _ := rfl
  act a := s.unipotentConj (s.blockP a)
  rel a u := Subtype.ext (inv_mul_cancel_right (s.block a * u.val) _).symm

section

variable [MeasurableSpace R]
  (du : Measure (s.unipotent R)) (da : Measure (∀ i, MGL (s.size i) R))

/-- Haar measure on parabolic from measures on unipotent and Levi. -/
abbrev parabolicHaar : Measure (s.parabolic R) :=
  s.parabolicSD.haar du da

lemma lintegral_parabolicHaar [BorelSpace R] [LocallyCompactSpace R]
    [SecondCountableTopology R] [T2Space R] [UnitVol R] [IsUnitVol R] [CharactersDetermined R]
    [IsHaarMeasure du] {f : s.parabolic R → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂(s.parabolicHaar du da) =
      ∫⁻ a, ENNReal.ofReal (s.delta a)⁻¹ *
        ∫⁻ u, f (s.parabolicEquiv.symm (u, a)) ∂du ∂da :=
  s.parabolicSD.lintegral_haar du da (s.jacobian_unipotentConj_block du) hf

end

variable [LocallyCompactSpace R] [SecondCountableTopology R] [T2Space R]
  [UnitVol R] [IsUnitVol R] [CharactersDetermined R]

lemma modularCharacter_parabolic (p : s.parabolic R) :
    (modularCharacter p : ℝ) = s.delta (s.proj p) := by
  borelize R
  obtain ⟨u, a, rfl⟩ := s.parabolicSD.surject p
  have hu : s.proj (s.parabolicSD.i u) = 1 :=
    (s.mem_unipotent_iff_proj _).mp u.prop
  have ha : s.proj (s.parabolicSD.j a) = a := s.proj_blockP a
  rw [map_mul, NNReal.coe_mul, s.parabolicSD.modular_i,
    s.parabolicSD.modular_j a (s.jacobian_unipotentConj_block haar a),
    map_mul, hu, ha]
  simp

lemma modularCharacter_lower (p : s.lower R) :
    (modularCharacter p : ℝ) = (s.delta (s.lowerProj p))⁻¹ := by
  let e : s.lower R ≃ₜ* s.parabolic R :=
    { s.lowerEquiv with
      continuous_toFun := s.continuous_lowerEquiv
      continuous_invFun := s.continuous_lowerEquiv_symm }
  rw [← modularCharacter_equiv e, modularCharacter_parabolic, ← map_inv]
  have h (i) : detNorm ((s.lowerProj p)⁻¹ i) = detNorm (s.proj (e p) i) := by
    rw [Pi.inv_apply, lowerProj_def, map_inv]
    change (detNorm (transpose (s.proj (e p) i)⁻¹))⁻¹ = _
    rw [detNorm_transpose, map_inv, inv_inv]
  simp only [delta_apply, h]

end Blocks

namespace MGL

variable (n R)

/-- Direct diagonal coordinates for the Borel. -/
def borelSD : SD (unip n R) (Fin n → Rˣ) (borel n R) where
  i := Subgroup.inclusion unip_le_borel
  j := diag.codRestrict _ diag_mem_borel
  equiv := borelHomeomorph.symm
  eq_mul _ := rfl
  act a := (Blocks.ones n).unipotentConj ⟨diag a, diag_mem_borel a⟩
  rel a u := Subtype.ext (inv_mul_cancel_right (diag a * u.val) _).symm

variable {n R}

section

variable [MeasurableSpace R]
  (du : Measure (unip n R)) (da : Measure (Fin n → Rˣ))

/-- Borel Haar measure from unipotent and diagonal measures. -/
abbrev borelHaar : Measure (borel n R) :=
  (borelSD n R).haar du da

lemma lintegral_borelHaar [BorelSpace R] [LocallyCompactSpace R]
    [SecondCountableTopology R] [T2Space R] [UnitVol R] [IsUnitVol R] [CharactersDetermined R]
    [IsHaarMeasure du] {f : borel n R → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂(borelHaar du da) =
      ∫⁻ a, ENNReal.ofReal (borelDelta a)⁻¹ *
        ∫⁻ u, f (borelEquiv.symm (u, a)) ∂du ∂da :=
  (borelSD n R).lintegral_haar du da (jacobian_unipConj_diag du) hf

end

variable [LocallyCompactSpace R] [SecondCountableTopology R] [T2Space R]
  [UnitVol R] [IsUnitVol R] [CharactersDetermined R]

lemma modularCharacter_borel (b : borel n R) :
    (modularCharacter b : ℝ) = borelDelta (diagProj b) :=
  ((Blocks.ones n).modularCharacter_parabolic b).trans (delta_borel b)

end MGL
end OAI.NumberTheory.Langlands
