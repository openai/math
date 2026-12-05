module

public import OAI.Yamabe.Surgery.CalibrationBasic
public import OAI.Yamabe.Surgery.CalibrationAlmostKahlerPoint
import OAI.Yamabe.Surgery.CoframeWedgeGeometry
import OAI.Yamabe.Monopole.AlmostKahlerTorsion

namespace OAI

/-!
# Twisted almost Kähler data: pullback and the frame prescription
-/

set_option autoImplicit false
public noncomputable section
namespace Yamabe.Surgery
open Manifolds

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open Monopole

lemma SignedCalibration.almostKahler_pull (L : E →L[ℝ] F) (w : SignedCalibration F) :
    (w.pull L).almostKahler = w.almostKahler.pull L := by
  refine TwistedAlmostKahler.ext rfl ?_
  rw [tripod_almostKahler, ← pull_flip]
  simp only [TwistedAlmostKahler.pull, tripod_almostKahler, Set.image_union, trio, pull, Set.image_image,
    Alternating.pull_sub, Alternating.pull_scalarWedge]

lemma CalibrationClass.almostKahler_pull (L : E →L[ℝ] F) (w : CalibrationClass F) :
    (w.pull L).almostKahler = w.almostKahler.pull L := by
  induction w using CalibrationClass.inductionOn with
  | bolt w => rw [← SignedCalibration.forgetSign_pull, SignedCalibration.almostKahler_forgetSign, SignedCalibration.almostKahler_pull, SignedCalibration.almostKahler_forgetSign]

namespace SignedCalibration
variable (e f : Alternating E ℂ 1) (q : ℝ) (l : Alternating E ℝ 1) (n : Alternating E ℂ 3)

lemma mem_trio_ofFrame {t} :
    t ∈ (ofFrame e f q l n).trio ↔ ∃ z : ℂ, ‖z‖ = 1 ∧
      t = (complexArea e + complexArea f, z • (e ⋏ᵢ f), z • (n - l ⋏ᵣ (e ⋏ᵢ f)), z • n) := by
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨z, hz, ?_⟩
    simp [swedge_smul_complex, smul_sub]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨_, ⟨z, hz, rfl⟩, ?_⟩
    simp [swedge_smul_complex, smul_sub]

lemma almostKahler_ofFrame :
    (ofFrame e f q l n).almostKahler = TwistedAlmostKahler.ofFrame (mkQuad e f) q (n - l ⋏ᵣ (e ⋏ᵢ f)) n := by
  refine TwistedAlmostKahler.ext rfl ?_
  rw [tripod_almostKahler, flip_ofFrame]
  ext t : 1
  have bar {k : ℕ} (u : Alternating E ℂ k) : TwistedAlmostKahler.bar u = conjPart u := rfl
  simp only [bar, Set.mem_union, mem_trio_ofFrame, TwistedAlmostKahler.ofFrame, TwistedAlmostKahler.orbit,
    omega_mkQuad, beta_mkQuad, Set.mem_ofPred_eq, complexArea_conjPart,
    neg_add, conjPart_sub, conjPart_swedge, conjPart_complexWedge,
    and_or_left, exists_or]

lemma represents_ofFrame (h : (mkQuad e f).IsInvertible) :
    TwistedAlmostKahler.Represents (ofFrame e f q l n).metric (ofFrame e f q l n).almostKahler (mkQuad e f)
      (n - l ⋏ᵣ (e ⋏ᵢ f)) n where
  inv := h
  metric := by simp
  formOrbit := by rw [almostKahler_ofFrame]; rfl

end SignedCalibration
end Yamabe.Surgery

end
end OAI

namespace OAI

/-!
# Nondegeneracy

For represented recipes in four dimensions, the metric is positive
definite iff the area square is nonzero iff the coframe has full rank.
-/

set_option autoImplicit false
public noncomputable section
namespace Yamabe.Surgery
open Manifolds

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open Monopole Module Function
open scoped RealInnerProductSpace

lemma isGram_gram_iff (θ : E →L[ℝ] E4) : IsGram (TwistedAlmostKahler.gram θ) ↔ Injective θ := by
  constructor
  · intro h
    apply (injective_iff_map_eq_zero θ).mpr
    intro x hx
    by_contra hx'
    have hp : 0 < ⟪θ x, θ x⟫ := h.pos hx'
    simp [hx] at hp
  · exact fun h => {
      symm := fun x y => real_inner_comm (θ y) (θ x)
      pos := fun {x} hx =>
        show 0 < ⟪θ x, θ x⟫ from real_inner_self_pos.mpr fun h' =>
          hx (h (h'.trans (map_zero θ).symm)) }

namespace SignedCalibration
variable (e f : Alternating E ℂ 1) (q : ℝ) (l : Alternating E ℝ 1) (n : Alternating E ℂ 3)

lemma isGram_ofFrame_iff :
    IsGram (ofFrame e f q l n).metric ↔ Injective (mkQuad e f) := by
  rw [g_ofFrame, ← gram_mkQuad, isGram_gram_iff]

lemma volume_ofFrame_apply (v : Fin 4 → E) :
    (ofFrame e f q l n).volume v = E4.basis.toBasis.det (mkQuad e f ∘ v) := by
  rw [volume, area_ofFrame, ← omega_mkQuad, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, TwistedAlmostKahler.omega_sq_apply]
  ring

lemma volume_ofFrame_ne_zero_iff :
    (ofFrame e f q l n).volume ≠ 0 ↔ Surjective (mkQuad e f) := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ : ∃ v, (ofFrame e f q l n).volume v ≠ 0 := by
      by_contra! hv
      exact h (DFunLike.ext _ _ hv)
    rw [volume_ofFrame_apply] at hv
    have hs := (E4.basis.toBasis.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr hv)).2
    change Surjective (mkQuad e f).toLinearMap
    apply LinearMap.range_eq_top.mp
    rw [eq_top_iff, ← hs, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨v i, rfl⟩
  · intro h h0
    choose v hv using fun i => h (E4.basis.toBasis i)
    have hv' : mkQuad e f ∘ v = E4.basis.toBasis := funext hv
    have := volume_ofFrame_apply e f q l n v
    rw [hv', Basis.det_self, h0] at this
    exact zero_ne_one this

lemma Representable.volume_ne_zero_iff {w : SignedCalibration E} (h : w.Representable)
    (hd : finrank ℝ E = 4) :
    w.volume ≠ 0 ↔ IsGram w.metric := by
  have := finite_of_finrank_eq_succ hd
  obtain ⟨e, f, q, l, n, rfl⟩ := h
  rw [volume_ofFrame_ne_zero_iff, isGram_ofFrame_iff]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (mkQuad e f).toLinearMap) (by simp [E4, hd])).symm

lemma volume_ofFrame_ne_zero_iff_isInvertible (hd : finrank ℝ E = 4) :
    (ofFrame e f q l n).volume ≠ 0 ↔ (mkQuad e f).IsInvertible := by
  constructor
  · rw [(rep_ofFrame ..).volume_ne_zero_iff hd, isGram_ofFrame_iff]
    intro h
    have := finite_of_finrank_eq_succ hd
    exact ⟨(LinearMap.linearEquivOfInjective (mkQuad e f).toLinearMap h
      (by simp [E4, hd])).toContinuousLinearEquiv, rfl⟩
  · rw [volume_ofFrame_ne_zero_iff]
    exact fun h => h.surjective

end SignedCalibration

lemma CalibrationClass.Representable.volume_ne_zero_iff {w : CalibrationClass E}
    (h : w.Representable) (hd : finrank ℝ E = 4) :
    w.volume ≠ 0 ↔ IsGram w.metric := by
  obtain ⟨_, h, rfl⟩ := h
  rw [SignedCalibration.volume_forgetSign, SignedCalibration.g_forgetSign, h.volume_ne_zero_iff hd]

end Yamabe.Surgery

end

end OAI
