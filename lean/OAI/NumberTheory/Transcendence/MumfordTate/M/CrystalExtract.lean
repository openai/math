module

public import OAI.NumberTheory.Transcendence.MumfordTate.F.LogOp
public import OAI.NumberTheory.Transcendence.MumfordTate.M.Core

/-!
# Extracting the crystal gauge

For a complete probe, a Frobenius preserving flags, pairings and cusp
classes gives a Frobenius on the measurement. Even without a priori
control on the poles of inverse Frobenius of the original system, we
still control **both ways** on the measurement: on F by duality and
on T by constancy.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open Matrix Groups

variable {U F T : Type}
  [Fintype U] [DecidableEq U] [Fintype F] [DecidableEq F]
  [Fintype T] [DecidableEq T]

namespace IsGood

variable {R : Type} [CommRing R] {G : Matrix (U ⊕ F ⊕ T) (U ⊕ F ⊕ T) R}
  {b b' : Matrix F F R} {s : R} {t : Matrix T T R}

omit [Fintype U] [DecidableEq U] in
theorem quotient_isUnit (h : IsGood G b b' s t)
    (hb : IsUnit b) (hs : IsUnit s) (ht : IsUnit t) :
    IsUnit G.toBlocks₂₂ := by
  have hsb : IsUnit ((s • b).det) := by
    rw [det_smul]
    exact (hs.pow _).mul ((isUnit_iff_isUnit_det _).mp hb)
  rw [← h.pair, det_mul] at hsb
  rw [isUnit_iff_isUnit_det, ← fromBlocks_toBlocks G.toBlocks₂₂, h.flag.t,
    det_fromBlocks_zero₁₂, ← tblock, h.t_eq]
  exact (isUnit_of_mul_isUnit_right hsb).mul ((isUnit_iff_isUnit_det _).mp ht)

omit [DecidableEq U] in
theorem quotient_writer (h : IsGood G b b' s t) (q : GL (F ⊕ T) R)
    (hq : q.val = G.toBlocks₂₂) (x : (U ⊕ F ⊕ T) → R) :
    (glDual q).val.toBlocks₁₁ *ᵥ (s • (b *ᵥ fpart x)) =
      b' *ᵥ fpart (G *ᵥ x) := by
  have u : (glDual q).val.toBlocks₁₁ * (fblock G)ᵀ = 1 := by
    change q⁻¹.val.toBlocks₁₁ᵀ * _ = _
    rw [fblock, ← hq, ← transpose_mul, ← toBlocks₁₁_mul_lower (by rw [hq]; exact h.flag.t),
      Units.mul_inv, toBlocks₁₁_one, transpose_one]
  rw [← smul_mulVec, mulVec_mulVec, ← h.pair, h.flag.fpart_mulVec, mulVec_mulVec,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, u, Matrix.one_mul]

end IsGood

open scoped Polynomial LaurentSeries

namespace Probe.Adapted

variable {B : L.Base} {P : Probe B U F T} {A : Periods B (U ⊕ F ⊕ T)} {s : ℂ}
  (H : P.Adapted A s)

abbrev pairLine : Matrix F F B.line.R := H.pairPoly.map (algebraMap ℚ[X] _)

lemma pairLine_map_unit {R : Type} [CommRing R] (f : B.line.R →+* R) :
    IsUnit (H.pairLine.map f) :=
  IsUnit.map f.mapMatrix H.unit

end Probe.Adapted

open OAI.NumberTheory.Transcendence.MumfordTate.F

namespace Crystal

variable {B : L.Base} {p : ℕ} [Fact p.Prime]

abbrev inc (B) (p : ℕ) [Fact p.Prime] : SlopeRing B p →+* ℂ_[p]⸨X⸩ :=
  (Deep.slopeAlgebra _).val.toRingHom

variable (K : SlopeKit B p)

lemma here_poly (f : ℚ[X]) :
    inc B p (K.here (algebraMap _ _ f)) = cuspCp p f := by
  rw [inc]
  change (K.here _).val = _
  rw [K.coe_here, B.line.cusp_poly, ← laurentCp_coe,
    IsScalarTower.algebraMap_apply ℚ[X] (PowerSeries ℚ) ℚ⸨X⸩]
  rfl

lemma inc_algebraMap (c : ℂ_[p]) :
    inc B p (algebraMap _ _ c) = algebraMap _ _ c := rfl

/-- Preservation of the full cusp vector. -/
abbrev Preserves (G : Matrix (U ⊕ F ⊕ T) (U ⊕ F ⊕ T) (SlopeRing B p)) (η : (U ⊕ F ⊕ T) → PowerSeries ℚ) : Prop :=
  G.map (inc B p) *ᵥ (phi p ∘ cuspCp p ∘ η) = cuspCp p ∘ η

variable {P : Probe B U F T} {A : Periods B (U ⊕ F ⊕ T)} {s : ℂ} {η : (U ⊕ F ⊕ T) → PowerSeries ℚ}

variable (H : P.Complete A s η)

lemma wd_here :
    cuspCp p ∘ H.core.wd = (H.pairLine.map K.here).map (inc B p) *ᵥ fpart (cuspCp p ∘ η) := by
  have :
      (H.pairLine.map K.here).map (inc B p) =
        (H.pairPoly.map Polynomial.coeToPowerSeries.ringHom).map (cuspCp p) :=
    Matrix.ext fun _ _ => here_poly _ _
  rw [H.core_wd, this]
  exact funext fun _ => RingHom.map_mulVec _ _ _ _

lemma wd_there :
    phi p ∘ cuspCp p ∘ H.core.wd =
      (H.pairLine.map K.there).map (inc B p) *ᵥ fpart (phi p ∘ cuspCp p ∘ η) := by
  have :
      (H.pairLine.map K.there).map (inc B p) =
        ((H.pairLine.map K.here).map (inc B p)).map (phi p) :=
    Matrix.ext fun _ _ => K.coe_there _
  rw [wd_here K, this]
  exact funext fun _ => RingHom.map_mulVec (phi p).toRingHom _ _ _

theorem extract {G : Matrix (U ⊕ F ⊕ T) (U ⊕ F ⊕ T) (SlopeRing B p)} (he : Preserves G η)
    {μ : ℂ_[p]} (hm : μ ≠ 0) {t : GL T ℂ_[p]}
    (hg : IsGood G (H.pairLine.map K.there) (H.pairLine.map K.here)
      (algebraMap _ _ μ) (t.val.map (algebraMap _ _))) :
    CrystalGauge H.core (glDual t) := by
  obtain ⟨q, hq⟩ := hg.quotient_isUnit (H.pairLine_map_unit _)
    (hm.isUnit.map (algebraMap ℂ_[p] _)) (IsUnit.map (algebraMap ℂ_[p] _).mapMatrix t.isUnit)
  let q' := GeneralLinearGroup.map (inc B p) q
  have h := hg.map (inc B p)
  have hq' : q'.val = (G.map (inc B p)).toBlocks₂₂ :=
    congrArg (fun m => Matrix.map m (inc B p)) hq
  have hq0 : q'.val.toBlocks₁₂ = 0 := hq'.symm ▸ h.flag.t
  refine ⟨glDual q', μ⁻¹,
    { lowerLeft := ?_
      lowerRight := ?_
      slope := fun i j => ((glDual q).val i j).prop
      slope_inv := fun i j => ((glDual q)⁻¹.val i j).prop
      read := ?_
      write := ?_
      mu_ne_zero := inv_ne_zero hm }⟩
  · rw [glDual_val, toBlocks₂₁_transpose, toBlocks₁₂_units_inv hq0, transpose_zero]
  · have ht : lowerGL₂₂ q' hq0 = GeneralLinearGroup.map (algebraMap ℂ_[p] _) t := by
      ext
      rw [lowerGL₂₂_val, hq', ← tblock, h.t_eq]
      rfl
    change (glDual (lowerGL₂₂ q' hq0)).val = _
    rw [ht]
    rfl
  · change readVec (cuspCp p ∘ η) ᵥ* _ = _
    rw [← he, h.flag.readVec_mulVec, ← hq', glDual_val, vecMul_transpose, mulVec_mulVec,
      Units.inv_mul, one_mulVec]
    rfl
  · have hw := h.quotient_writer q' hq' (phi p ∘ cuspCp p ∘ η)
    rw [he, mulVec_smul, inc_algebraMap, IsScalarTower.algebraMap_smul, ← wd_here, ← wd_there] at hw
    conv_rhs => rw [← hw, inv_smul_smul₀ hm]

end Crystal
end OAI.NumberTheory.Transcendence.MumfordTate.M
