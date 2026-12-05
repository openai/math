module

public import OAI.Yamabe.Monopole.SpinCorrectionDef
import OAI.Yamabe.Monopole.AlmostKahlerOrbits
import OAI.Yamabe.Monopole.SpinPositive

namespace OAI

/-!
# The universal alternation constraints and their naturality

Work with possibly unrealizable pointwise data. Pullback to an isomorphic
space and changing the solder by a rotation transport solutions of the
constraints, hence transport `adjust`.
-/

set_option autoImplicit false

public section
namespace Yamabe.Monopole.TwistedAlmostKahler.Correction
open Manifolds
open scoped Yamabe.NormedInstances

variable {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {a : TwistedAlmostKahler E} {θ : E →L[ℝ] E4}

theorem fits_adjust (h : ∃! T, Fits a θ T) : Fits a θ (adjust a θ) := by
  rw [adjust, dite_eq_left h]
  exact h.exists.choose_spec

theorem adjust_or (a : TwistedAlmostKahler E) (θ : E →L[ℝ] E4) :
    Fits a θ (adjust a θ) ∨ adjust a θ = 0 := by
  by_cases h : ∃! T, Fits a θ T
  · exact .inl (fits_adjust h)
  · right
    rw [adjust, dite_eq_right h]

theorem adjust_eq {T : E →L[ℝ] Lie SO4} (h : Fits a θ T)
    (hu : ∀ T', Fits a θ T' → T' = T) :
    adjust a θ = T :=
  hu _ (fits_adjust ⟨T, h, hu⟩)

local notation:max "HolonomyTransfer " E:max => E →L[ℝ] Lie SO4

private theorem transfer_unique
    {b : TwistedAlmostKahler F} {ψ : F →L[ℝ] E4}
    (f : HolonomyTransfer E → HolonomyTransfer F) (g : HolonomyTransfer F → HolonomyTransfer E)
    (hf : ∀ t, Fits a θ t → Fits b ψ (f t))
    (hg : ∀ t, Fits b ψ t → Fits a θ (g t))
    (hfg : ∀ t, f (g t) = t)
    (ha : ∃! t, Fits a θ t) : ∃! t, Fits b ψ t := by
  obtain ⟨t, ht, hu⟩ := ha
  refine ⟨f t, hf _ ht, fun u h => ?_⟩
  exact (hfg u).symm.trans (congrArg f (hu _ (hg _ h)))

private theorem transfer
    {b : TwistedAlmostKahler F} {ψ : F →L[ℝ] E4}
    (f : HolonomyTransfer E → HolonomyTransfer F) (g : HolonomyTransfer F → HolonomyTransfer E)
    (hf : ∀ t, Fits a θ t → Fits b ψ (f t))
    (hg : ∀ t, Fits b ψ t → Fits a θ (g t))
    (hfg : ∀ t, f (g t) = t)
    (hgf : ∀ t, g (f t) = t)
    (hz : f 0 = 0) :
    adjust b ψ = f (adjust a θ) := by
  by_cases ha : ∃! t, Fits a θ t
  · have hb := transfer_unique f g hf hg hfg ha
    exact hb.unique (fits_adjust hb) (hf _ (fits_adjust ha))
  · have hb := mt (transfer_unique g f hg hf hgf) ha
    rw [adjust, dite_eq_right hb, adjust, dite_eq_right ha, hz]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

section Pull
variable {L : F →L[ℝ] E}

private theorem pull_pair (ω : Alternating E V 2) (x y : F) :
    Alternating.pull L ω ![x, y] = ω ![L x, L y] := by
  change ω (L ∘ ![x, y]) = _
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem pull_triple (N : Alternating E V 3) (x y z : F) :
    Alternating.pull L N ![x, y, z] = N ![L x, L y, L z] := by
  change N (L ∘ ![x, y, z]) = _
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem act_pull (hL : L.IsInvertible) (hθ : θ.IsInvertible)
    (t : Lie SO4) (ω : Alternating E V 2) (x y : F) :
    act (θ ∘L L) t (Alternating.pull L ω) x y =
      act θ t ω (L x) (L y) := by
  have h (z : E4) : L ((θ ∘L L).inverse z) = θ.inverse z := by
    apply Function.LeftInverse.injective hθ.inverse_apply_self
    rw [hθ.self_apply_inverse]
    exact (hθ.comp hL).self_apply_inverse z
  simp only [act, pull_pair, ContinuousLinearMap.comp_apply, h]

private theorem cycle_pull (hL : L.IsInvertible) (hθ : θ.IsInvertible)
    (T : HolonomyTransfer E) (ω : Alternating E V 2) (x y z : F) :
    cycle (θ ∘L L) (T ∘L L) (Alternating.pull L ω) x y z =
      cycle θ T ω (L x) (L y) (L z) := by
  simp only [cycle, act_pull hL hθ, ContinuousLinearMap.comp_apply]

private theorem fits_pull (hL : L.IsInvertible) (hθ : θ.IsInvertible)
    (T : HolonomyTransfer E) (h : Fits a θ T) :
    Fits (pull L a) (θ ∘L L) (T ∘L L) := by
  refine ⟨fun x => h.1 (L x), ?_⟩
  rintro ω' β' N₀' N' ⟨⟨ω, β, N₀, N⟩, hmem, he⟩ x y z
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl,rfl,rfl,rfl⟩ := he
  rw [cycle_pull hL hθ, cycle_pull hL hθ, pull_triple]
  exact h.2 ω β N₀ N hmem _ _ _

theorem pull_natural (hL : L.IsInvertible) (hθ : θ.IsInvertible) :
    adjust (pull L a) (θ ∘L L) = adjust a θ ∘L L := by
  refine transfer (fun T => T ∘L L) (fun T => T ∘L L.inverse)
    (fits_pull hL hθ) ?_ ?_ ?_ rfl
  · intro T h
    have h' := fits_pull hL.inverse (hθ.comp hL) T h
    rwa [← pull_comp, ContinuousLinearMap.comp_assoc,
      show L ∘L L.inverse = .id ℝ E from ContinuousLinearMap.ext hL.self_apply_inverse,
      pull_id, ContinuousLinearMap.comp_id] at h'
  · intro T
    apply ContinuousLinearMap.ext; intro x
    exact congrArg T (hL.inverse_apply_self x)
  · intro T
    apply ContinuousLinearMap.ext; intro x
    exact congrArg T (hL.self_apply_inverse x)

end Pull

section Rotate

open Lie (Ad)
open SO4 (mat)

private theorem neg_Ad_zero (r : SO4) (x : Lie SO4) (hx : x.2 = 0) :
    (Ad SO4 r x).2 = 0 := by
  rw [SO4.snd_Ad, hx, map_zero]

private theorem mat_inv (r : SO4) : (mat r).IsInvertible :=
  ⟨(SO4.val r).toContinuousLinearEquiv, rfl⟩

open scoped Quaternion in
private theorem axes_intertwine (r : SO4) (t : Lie SO4) (x : E4) :
    OrthogonalAction.actionDerivative SO4 E4 (Ad SO4 r t) (mat r x) =
      mat r (OrthogonalAction.actionDerivative SO4 E4 t x) := by
  apply E4.quat.injective
  obtain ⟨s,rfl⟩ := Spin4.surjective_rot r
  have hc (g : Sp1) (q : ℍ) : star (g : ℍ) * ((g : ℍ) * q) = q := by
    rw [← mul_assoc, Sp1.star_mul_self, one_mul]
  have hdr (X : Lie SO4) (y : E4) :
      E4.quat (OrthogonalAction.actionDerivative SO4 E4 X y) =
        ImaginaryQuaternion.quat X.2 * E4.quat y - E4.quat y * ImaginaryQuaternion.quat X.1 :=
    SO4.quat_gl_dLie X y
  simp only [hdr, SO4.mat_apply, Spin4.quat_rot, SO4.fst_Ad, SO4.snd_Ad,
    SO4.adPos_rot, SO4.adNeg_rot, mul_sub, sub_mul]
  rw [Sp1.lie_Ad_apply, Sp1.lie_Ad_apply, Sp1.quat_ad, Sp1.quat_ad]
  simp only [mul_assoc, hc]

local notation:max "AD " r:max => ContinuousLinearEquiv.toContinuousLinearMap (Ad SO4 r)

private theorem act_rotate (r : SO4) (hθ : θ.IsInvertible)
    (t : Lie SO4) (ω : Alternating E V 2) (x y : E) :
    act (mat r ∘L θ) (Ad SO4 r t) ω x y = act θ t ω x y := by
  have h (z : E4) : (mat r ∘L θ).inverse (mat r z) = θ.inverse z := by
    have hi := (mat_inv r).comp hθ
    apply Function.LeftInverse.injective hi.inverse_apply_self
    rw [hi.self_apply_inverse, ContinuousLinearMap.comp_apply, hθ.self_apply_inverse]
  simp only [act, ContinuousLinearMap.comp_apply, axes_intertwine, h]

private theorem cycle_rotate (r : SO4) (hθ : θ.IsInvertible)
    (T : HolonomyTransfer E) (ω : Alternating E V 2) (x y z : E) :
    cycle (mat r ∘L θ) (AD r ∘L T) ω x y z = cycle θ T ω x y z := by
  simp only [cycle, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    act_rotate r hθ]

private theorem fits_rotate (r : SO4) (hθ : θ.IsInvertible)
    (T : HolonomyTransfer E) (h : Fits a θ T) :
    Fits a (mat r ∘L θ) (AD r ∘L T) := by
  refine ⟨fun x => neg_Ad_zero _ _ (h.1 x), ?_⟩
  intro ω β N₀ N hm x y z
  rw [cycle_rotate r hθ, cycle_rotate r hθ]
  exact h.2 _ _ _ _ hm x y z

theorem rotate_natural (r : SO4) (hθ : θ.IsInvertible) :
    adjust a (mat r ∘L θ) = AD r ∘L adjust a θ := by
  refine transfer (fun T => AD r ∘L T) (fun T => AD (r⁻¹) ∘L T)
    (fits_rotate r hθ) ?_ ?_ ?_ ?_
  · intro T h
    have h' := fits_rotate r⁻¹ ((mat_inv r).comp hθ) T h
    rw [← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.mul_def, ← map_mul,
      inv_mul_cancel, map_one] at h'
    exact h'
  · intro T
    rw [Lie.Ad_inv]
    apply ContinuousLinearMap.ext
    intro x
    exact ContinuousLinearEquiv.apply_symm_apply _ _
  · intro T
    rw [Lie.Ad_inv]
    apply ContinuousLinearMap.ext
    intro x
    exact ContinuousLinearEquiv.symm_apply_apply _ _
  · simp

end Rotate

end Yamabe.Monopole.TwistedAlmostKahler.Correction

end

end OAI
