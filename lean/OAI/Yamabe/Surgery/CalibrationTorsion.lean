module

public import OAI.Yamabe.Surgery.CalibrationNondegeneracy
public import OAI.Yamabe.Surgery.CalibrationBounds
public import OAI.Yamabe.Monopole.AlmostKahlerTorsion
import OAI.Yamabe.Surgery.CoframeWedgeIdentities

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

lemma torsion_pull {L : E →L[ℝ] F} (h : L.IsInvertible) (w : CalibrationClass F) :
    (pull L w).torsion = w.torsion := by
  rw [torsion, g_pull, almostKahler_pull, torsion]
  exact TwistedAlmostKahler.torsion_pull _ _ _ h

lemma bound_pull {L : E →L[ℝ] F} (h : L.IsInvertible) (w : CalibrationClass F) :
    Bound B C (pull L w) ↔ Bound B C w := by
  rw [bound_iff, bound_iff, g_pull, almostKahler_pull, TwistedAlmostKahler.bound_pull_iff h]

lemma Bound.pull {w : CalibrationClass F} (hw : Bound B C w) {L : E →L[ℝ] F} (h : L.IsInvertible) :
    Bound B C (w.pull L) := (bound_pull h w).mpr hw

lemma torsion_norm_nonneg (w : CalibrationClass E) : 0 ≤ w.torsion.norm := by
  have := TwistedAlmostKahler.torsion_bounds w.metric w.almostKahler
  exact this.2.1.trans this.2.2

lemma torsion_p_le_norm (w : CalibrationClass E) : w.torsion.p ≤ w.torsion.norm := by
  exact (TwistedAlmostKahler.torsion_bounds w.metric w.almostKahler).2.2

end CalibrationClass

open scoped RealInnerProductSpace

lemma UnitBallBound.torque {θ : E →L[ℝ] E4} {n : Alternating E ℂ 3}
    (hn : UnitBallBound (TwistedAlmostKahler.gram θ) C n) (hi : θ.IsInvertible) :
    ‖TwistedAlmostKahler.wedgeCoefficients θ n‖ ≤ 2 * C := by
  have unit (i : Fin 4) : TwistedAlmostKahler.gram θ (TwistedAlmostKahler.frame θ i) (TwistedAlmostKahler.frame θ i) ≤ 1 := by
    change ⟪θ (TwistedAlmostKahler.frame θ i), θ (TwistedAlmostKahler.frame θ i)⟫ ≤ 1
    simp [TwistedAlmostKahler.apply_frame _ hi]
  have entry (i : Fin 4) : ‖TwistedAlmostKahler.wedgeCoefficients θ n i‖ ≤ C := by
    rw [TwistedAlmostKahler.wedgeCoefficients_entries _ _ hi]
    fin_cases i <;> simp <;> apply hn <;> intro j <;> fin_cases j <;> exact unit _
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) hn.nonneg)
  rw [EuclideanSpace.norm_sq_eq]
  refine le_trans (Finset.sum_le_sum (g := fun _ => C^2) fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (entry i) 2) ?_
  simp
  exact le_of_eq (by ring)

namespace SignedCalibration

lemma torsion_pull {L : E →L[ℝ] F} (h : L.IsInvertible) (w : SignedCalibration F) :
    (pull L w).torsion = w.torsion :=
  CalibrationClass.torsion_pull h w.forgetSign

lemma bound_pull {L : E →L[ℝ] F} (h : L.IsInvertible) (w : SignedCalibration F) :
    Bound B C (pull L w) ↔ Bound B C w := by
  rw [← bound_forgetSign, forgetSign_pull, CalibrationClass.bound_pull h, bound_forgetSign]

lemma Bound.pull {w : SignedCalibration F} (hw : Bound B C w) {L : E →L[ℝ] F} (h : L.IsInvertible) :
    Bound B C (w.pull L) := (bound_pull h w).mpr hw

lemma torsion_norm_nonneg (w : SignedCalibration E) : 0 ≤ w.torsion.norm :=
    w.forgetSign.torsion_norm_nonneg

lemma torsion_p_le_norm (w : SignedCalibration E) : w.torsion.p ≤ w.torsion.norm :=
    w.forgetSign.torsion_p_le_norm

variable {w : SignedCalibration E} {e f : Alternating E ℂ 1} {q : ℝ} {l : Alternating E ℝ 1} {n : Alternating E ℂ 3}

lemma torsion_eq_sizes (hw : w = ofFrame e f q l n) (hi : (mkQuad e f).IsInvertible) :
    w.torsion = TwistedAlmostKahler.sizes (mkQuad e f) (n - l ⋏ᵣ (e ⋏ᵢ f)) n := by
  subst w
  exact (represents_ofFrame e f q l n hi).torsion_eq

lemma torsion_eq_zero (hw : w = ofFrame e f q l n) (hi : ¬(mkQuad e f).IsInvertible) :
    w.torsion = ⟨0, 0, 0⟩ := by
  subst w
  unfold torsion TwistedAlmostKahler.torsion
  rw [dite_eq_right]
  rintro ⟨_, θ, _, _, hr, -⟩
  apply hi
  have hd : Module.finrank ℝ E = 4 := by
    obtain ⟨j, -⟩ := hr.inv
    simpa [E4] using j.toLinearEquiv.finrank_eq
  rw [← volume_ofFrame_ne_zero_iff_isInvertible e f q l n hd,
      (rep_ofFrame ..).volume_ne_zero_iff hd, hr.metric, isGram_gram_iff]
  exact hr.inv.injective

private lemma torque_bound (hw : w = ofFrame e f q l n) (hi : (mkQuad e f).IsInvertible)
    {m : Alternating E ℂ 3} (hm : UnitBallBound w.metric C m) :
    ‖TwistedAlmostKahler.wedgeCoefficients (mkQuad e f) m‖ ≤ 2 * C := by
  subst w
  rw [g_ofFrame, ← gram_mkQuad] at hm
  exact hm.torque hi

lemma torsion_norm_le (hw : w = ofFrame e f q l n) (hn : UnitBallBound w.metric C n) :
    w.torsion.norm ≤ 2 * C := by
  by_cases hi : (mkQuad e f).IsInvertible
  · rw [torsion_eq_sizes hw hi]; exact torque_bound hw hi hn
  · rw [torsion_eq_zero hw hi]; exact mul_nonneg (by norm_num) hn.nonneg

lemma torsion_bare_le (hw : w = ofFrame e f q l n)
    (hn : UnitBallBound w.metric C (n - l ⋏ᵣ (e ⋏ᵢ f))) :
    w.torsion.bare ≤ 2 * C := by
  by_cases hi : (mkQuad e f).IsInvertible
  · rw [torsion_eq_sizes hw hi]; exact torque_bound hw hi hn
  · rw [torsion_eq_zero hw hi]; exact mul_nonneg (by norm_num) hn.nonneg

private lemma torque_sub (θ : E →L[ℝ] E4) (a b : Alternating E ℂ 3) :
    TwistedAlmostKahler.wedgeCoefficients θ (a - b) = TwistedAlmostKahler.wedgeCoefficients θ a - TwistedAlmostKahler.wedgeCoefficients θ b := by
  ext i : 1
  change _ = TwistedAlmostKahler.wedgeCoefficients θ a i - TwistedAlmostKahler.wedgeCoefficients θ b i
  simp only [TwistedAlmostKahler.wedgeCoefficients_apply, Alternating.scalarWedge_sub_right, ContinuousAlternatingMap.sub_apply]
  ring

lemma Representable.τ_bare_le (hw : w.Representable) (hl : UnitBallBound w.metric C w.logDerivative) :
    w.torsion.bare ≤ w.torsion.norm + 12 * C := by
  obtain ⟨e, f, q, l, n, hw⟩ := hw
  by_cases hi : (mkQuad e f).IsInvertible
  · subst w
    have hp := torque_bound (show ofFrame e f q l n = _ from rfl) hi
      (hl.swedge (bound_beta e f q l n))
    rw [l_ofFrame] at hp
    rw [torsion_eq_sizes rfl hi]
    simp only [TwistedAlmostKahler.sizes]
    rw [torque_sub]
    refine (norm_sub_le ..).trans (add_le_add le_rfl (hp.trans ?_))
    norm_num [Nat.choose]
    exact le_of_eq (by ring)
  · rw [torsion_eq_zero hw hi]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) hl.nonneg)

open Complex (I)

/-- The P-couplings read from the two complex pairings in the dual frame. -/
lemma short_torque_mkQuad (e f : Alternating E ℂ 1) (m : Alternating E ℂ 3) :
    Calibration.short (TwistedAlmostKahler.wedgeCoefficients (mkQuad e f) m) =
    Real.sqrt ((‖(e ⋏ᵢ m) (TwistedAlmostKahler.frame (mkQuad e f))‖ ^ 2 +
      ‖(f ⋏ᵢ m) (TwistedAlmostKahler.frame (mkQuad e f))‖ ^ 2)/4) := by
  have h (i j : Fin 4) (z : Alternating E ℂ 1)
      (hi : TwistedAlmostKahler.co (mkQuad e f) i = rePart z)
      (hj : TwistedAlmostKahler.co (mkQuad e f) j = imPart z) :
      TwistedAlmostKahler.wedgeCoefficients (mkQuad e f) m i + I * TwistedAlmostKahler.wedgeCoefficients (mkQuad e f) m j =
      -((z ⋏ᵢ m) (TwistedAlmostKahler.frame (mkQuad e f))) := by
    rw [TwistedAlmostKahler.wedgeCoefficients_apply, TwistedAlmostKahler.wedgeCoefficients_apply, hi, hj, complexWedge_decomp_left,
        ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
        smul_eq_mul, mul_neg, neg_add]
  rw [Calibration.short, h 0 1 e, h 2 3 f, norm_neg, norm_neg]
  all_goals rw [co_mkQuad]; rfl

private lemma complexWedge_cancel (d e f : Alternating E ℂ 1) :
    e ⋏ᵢ (d ⋏ᵢ (e ⋏ᵢ f)) = 0 := by
  have sq : e ⋏ᵢ e = 0 := by
    ext v : 1
    rw [complexWedge_one_one, mul_comm, sub_self]
    rfl
  have van : e ⋏ᵢ (e ⋏ᵢ f) = 0 := by
    refine (complexWedge_assoc e e f).symm.trans ?_
    rw [sq, complexWedge_zero_left]
  refine (complexWedge_assoc e d (e ⋏ᵢ f)).symm.trans ?_
  rw [swap_complexWedge d e, complexWedge_neg_left, complexWedge_assoc, van, complexWedge_zero_right]
  simp

lemma short_torque_sub (e f d : Alternating E ℂ 1) (m : Alternating E ℂ 3) :
    Calibration.short (TwistedAlmostKahler.wedgeCoefficients (mkQuad e f) (m - d ⋏ᵢ (e ⋏ᵢ f))) =
    Calibration.short (TwistedAlmostKahler.wedgeCoefficients (mkQuad e f) m) := by
  have van : f ⋏ᵢ (d ⋏ᵢ (e ⋏ᵢ f)) = 0 := by
    rw [swap_complexWedge f e, complexWedge_neg_right, complexWedge_neg_right, complexWedge_cancel, neg_zero]
  rw [short_torque_mkQuad, short_torque_mkQuad, complexWedge_sub_right, complexWedge_sub_right,
      complexWedge_cancel, van, sub_zero, sub_zero]

lemma torsion_p_le (hw : w = ofFrame e f q l n) (d : Alternating E ℂ 1)
    (hn : UnitBallBound w.metric C (n - d ⋏ᵢ (e ⋏ᵢ f))) :
    w.torsion.p ≤ 2 * C := by
  by_cases hi : (mkQuad e f).IsInvertible
  · rw [torsion_eq_sizes hw hi]
    simp only [TwistedAlmostKahler.sizes]
    rw [← short_torque_sub e f d]
    exact (Calibration.short_le_norm _).trans (torque_bound hw hi hn)
  · rw [torsion_eq_zero hw hi]; exact mul_nonneg (by norm_num) hn.nonneg

end SignedCalibration

lemma CalibrationClass.Representable.τ_bare_le {w : CalibrationClass E} (hw : w.Representable)
    (hl : UnitBallBound w.metric C w.logDerivative) :
    w.torsion.bare ≤ w.torsion.norm + 12 * C := by
  obtain ⟨_, hv, rfl⟩ := hw
  exact hv.τ_bare_le hl

end Yamabe.Surgery

end

end OAI
