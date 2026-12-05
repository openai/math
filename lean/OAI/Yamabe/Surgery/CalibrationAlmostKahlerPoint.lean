module

public import OAI.Yamabe.Surgery.CalibrationAlmostKahlerData
public import OAI.Yamabe.Surgery.CalibrationPoint
import OAI.Yamabe.Surgery.CoframeWedgePoint

namespace OAI

set_option autoImplicit false
public noncomputable section
namespace Yamabe.Surgery
open Manifolds

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open Monopole
variable {B C : ℝ}

namespace CalibrationClass

@[simp] lemma q_almostKahler (w : CalibrationClass E) : w.almostKahler.q = w.weight := rfl

lemma bound_iff (w : CalibrationClass E) :
    Bound B C w ↔ TwistedAlmostKahler.Bound B C w.metric w.almostKahler := by
  constructor <;> rintro ⟨a,b,c,d⟩ <;> exact ⟨a,b,c,d⟩

lemma Bound.ak {w : CalibrationClass E} (h : Bound B C w) :
    TwistedAlmostKahler.Bound B C w.metric w.almostKahler :=
  (bound_iff w).mp h

lemma Bound.mono {w : CalibrationClass E} (h : Bound B C w) {B' C' : ℝ}
    (hB : 0 < B) (hB' : B ≤ B') (hC' : C ≤ C') :
    Bound B' C' w where
  weight := ⟨(inv_anti₀ hB hB').trans h.weight.1,
    h.weight.2.trans hB'⟩
  bare := h.bare.trans hC'
  norm := h.norm.trans hB'
  torsionRatio := h.torsionRatio

lemma Bound.mono_right {w : CalibrationClass E} (h : Bound B C w) {C' : ℝ} (hC : C ≤ C') :
    Bound B C' w :=
  ⟨h.weight, h.bare.trans hC, h.norm, h.torsionRatio⟩

end CalibrationClass

namespace SignedCalibration

variable (w : SignedCalibration E)

@[simp] lemma q_almostKahler : w.almostKahler.q = w.weight := rfl
@[simp] lemma almostKahler_forgetSign : w.forgetSign.almostKahler = w.almostKahler := rfl
@[simp] lemma torsion_forgetSign : w.forgetSign.torsion = w.torsion := rfl

lemma bound_iff : Bound B C w ↔ TwistedAlmostKahler.Bound B C w.metric w.almostKahler := by
  constructor <;> rintro ⟨a,b,c,d⟩ <;> exact ⟨a,b,c,d⟩

@[simp] lemma bound_forgetSign : CalibrationClass.Bound B C w.forgetSign ↔ Bound B C w := by
  rw [CalibrationClass.bound_iff, bound_iff]
  rfl

lemma Bound.ak {w : SignedCalibration E} (h : Bound B C w) :
    TwistedAlmostKahler.Bound B C w.metric w.almostKahler :=
  (bound_iff w).mp h

lemma Bound.forgetSign {w : SignedCalibration E} (h : Bound B C w) :
    CalibrationClass.Bound B C w.forgetSign :=
  (bound_forgetSign w).mpr h

lemma Bound.mono {w : SignedCalibration E} (h : Bound B C w) {B' C' : ℝ}
    (hB : 0 < B) (hB' : B ≤ B') (hC' : C ≤ C') :
    Bound B' C' w :=
  (bound_forgetSign w).mp (h.forgetSign.mono hB hB' hC')

@[simp] lemma almostKahler_flip : w.flip.almostKahler = w.almostKahler := congrArg CalibrationClass.almostKahler w.forgetSign_flip
@[simp] lemma torsion_flip : w.flip.torsion = w.torsion := congrArg CalibrationClass.torsion w.forgetSign_flip
@[simp] lemma bound_flip : Bound B C w.flip ↔ Bound B C w := by
  rw [← bound_forgetSign, forgetSign_flip, bound_forgetSign]

@[simp] lemma almostKahler_signed (s : ℤ) : (signed s w).almostKahler = w.almostKahler := congrArg CalibrationClass.almostKahler (w.forgetSign_signed s)
@[simp] lemma torsion_signed (s : ℤ) : (signed s w).torsion = w.torsion := congrArg CalibrationClass.torsion (w.forgetSign_signed s)
@[simp] lemma bound_signed (s : ℤ) : Bound B C (signed s w) ↔ Bound B C w := by
  rw [← bound_forgetSign, forgetSign_signed, bound_forgetSign]

lemma tripod_almostKahler : w.almostKahler.formOrbit = w.trio ∪ w.flip.trio := by
  ext t : 1
  simp only [almostKahler, CalibrationClass.almostKahler, Set.mem_iUnion, forgetSign_eq_iff, Set.mem_union]
  constructor
  · rintro ⟨v, (rfl | rfl), hv⟩
    · exact Or.inl hv
    · exact Or.inr hv
  · rintro (h | h)
    · exact ⟨_, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr rfl, h⟩

lemma Representable.axis_ak {w : SignedCalibration E} (h : w.Representable) :
    w.almostKahler.axis = {w.area, -w.area} := by
  unfold TwistedAlmostKahler.axis
  have h₁ := h.nonempty
  have h₂ : w.flip.phaseClass.Nonempty := h₁.image _
  rw [tripod_almostKahler, Set.image_union]
  simp [trio, Set.image_image, h₁, h₂, Set.pair_comm]

lemma Bound.mono_right {w : SignedCalibration E} (h : Bound B C w) {C' : ℝ} (hC : C ≤ C') :
    Bound B C' w :=
  ⟨h.weight, h.bare.trans hC, h.norm, h.torsionRatio⟩

end SignedCalibration

lemma CalibrationClass.Representable.axis_ak {w : CalibrationClass E} (h : w.Representable) :
    w.almostKahler.axis = w.axis := by
  obtain ⟨_, h', rfl⟩ := h
  exact h'.axis_ak

/-! ## The combined coframe -/

open scoped RealInnerProductSpace
variable (e f : Alternating E ℂ 1)

lemma packQuad_apply (p : ℂ × ℂ) :
    packQuad p = E4.mk p.1.re p.1.im p.2.re p.2.im := by
  ext i
  fin_cases i <;> rfl

lemma mkQuad_apply (x : E) :
    mkQuad e f x = E4.mk (e.to1 x).re (e.to1 x).im (f.to1 x).re (f.to1 x).im :=
  packQuad_apply (e.to1 x, f.to1 x)

lemma mkQuad_pull (L : F →L[ℝ] E) :
    mkQuad (e.pull L) (f.pull L) = mkQuad e f ∘L L := rfl

@[simp] lemma gram_mkQuad : TwistedAlmostKahler.gram (mkQuad e f) = complexGram e + complexGram f := by
  ext x y
  change ⟪mkQuad e f x, mkQuad e f y⟫ = ⟪e.to1 x, e.to1 y⟫ + ⟪f.to1 x, f.to1 y⟫
  rw [E4.inner_eq_sum, Fin.sum_univ_four, mkQuad_apply, mkQuad_apply]
  simp [Complex.inner]
  ring

lemma co_mkQuad (i : Fin 4) :
    TwistedAlmostKahler.co (mkQuad e f) i = ![rePart e, imPart e, rePart f, imPart f] i := by
  refine Eq.trans ?_ (Alternating.equiv1.apply_symm_apply _)
  fin_cases i <;> rfl

@[simp] lemma omega_mkQuad : TwistedAlmostKahler.omega (mkQuad e f) = complexArea e + complexArea f := by
  simp [TwistedAlmostKahler.omega, co_mkQuad, complexArea]

@[simp] lemma beta_mkQuad : TwistedAlmostKahler.beta (mkQuad e f) = e ⋏ᵢ f := by
  have zip (a : Alternating E ℂ 1) : TwistedAlmostKahler.zip (rePart a) (imPart a) = a := complexPair_parts a
  simp [TwistedAlmostKahler.beta, co_mkQuad, zip, complexWedge]

end Yamabe.Surgery

end

end OAI
