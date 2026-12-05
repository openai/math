module
public import OAI.Yamabe.Monopole.QuaternionSphereMaps
public import OAI.Yamabe.Monopole.QuaternionGroup
public import OAI.Yamabe.Manifolds.SmoothGroupHom.SmoothGroups
import OAI.Yamabe.Manifolds.Smooth.Operations
import Mathlib.Topology.TietzeExtension
import Mathlib.Geometry.Manifold.SmoothApprox

namespace OAI

/-!
Convert continuous homotopy to smooth homotopy for maps into the quaternion sphere.
-/

noncomputable section
namespace Yamabe.Monopole.Sp1

open Manifolds ContinuousMap Topology Filter
open scoped unitInterval Quaternion

universe u
variable {X : Type*} [TopologicalSpace X] [Space X]
  {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {i : X → E} {n : ℕ∞}

private theorem approx (hi : IsClosedEmbedding i) (si : Smooth n i)
    (H : I × X → Sp1) (c : Continuous H) :
    ∃ F : ℝ × X → ℍ, Smooth n F ∧ ∀ (t : I) x, ‖(H (t,x) : ℍ) - F (t,x)‖ < 1/3 := by
  let : TietzeExtension.{u} ℍ := TietzeExtension.of_homeo
    (Module.finBasis ℝ ℍ).equivFun.toContinuousLinearEquiv.toHomeomorph
  let f : C(I × X, ℍ) := ⟨_, continuous_coe.comp c⟩
  have e : IsClosedEmbedding (fun t : I => (t : ℝ)) := isClosed_Icc.isClosedEmbedding_subtypeVal
  obtain ⟨g, hg⟩ := f.exists_extension' (e.prodMap hi)
  obtain ⟨k, sk, w, -⟩ := g.continuous.exists_contDiff_approx (ε := fun _ => 1/3)
    n continuous_const (fun _ => by norm_num)
  refine ⟨fun z => k (z.1, i z.2), (Smooth.of_contDiff sk).comp (smooth_fst.prodMk (si.comp smooth_snd)), ?_⟩
  intro t x
  have eq : g (t, i x) = (H (t,x) : ℍ) := congrFun hg (t,x)
  rw [← eq, ← dist_eq_norm, dist_comm]
  exact w _

private theorem nz_add {t : ℝ} (ht : t ∈ unitInterval)
    {a b c d : ℍ} (h : ‖a‖ = 1) (hb : ‖a - b‖ < 1/3)
    (hc : ‖c‖ < 1/3) (hd : ‖d‖ < 1/3) :
    b + ((1 - t) • c + t • d) ≠ 0 := by
  intro eq
  have u := norm_add_le ((1 - t) • c) (t • d)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.1,
      Real.norm_of_nonneg (sub_nonneg.mpr ht.2), ← neg_eq_of_add_eq_zero_right eq, norm_neg] at u
  have v := norm_sub_norm_le a b
  linarith [mul_le_mul_of_nonneg_left hc.le (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left hd.le ht.1]

private theorem smooth_normalize {F : X → ℍ} (sf : Smooth n F) (nz : ∀ x, F x ≠ 0) :
    ∃ g : X → Sp1, Smooth n g ∧ ∀ x (a : Sp1), F x = a → g x = a := by
  refine ⟨fun x => mk (‖F x‖⁻¹ • F x) (by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (nz x))), ?_, ?_⟩
  · have sn : Smooth n (fun x => ‖F x‖) := by
      intro x
      have h : SmoothAt n (fun a : ℍ => ‖a‖) (F x) := by
        refine .of_eventually_contDiffAt ?_
        filter_upwards [eventually_ne_nhds (nz x)] with a ha
        exact contDiffAt_id.norm ℝ ha
      exact h.comp (sf x)
    exact (smooth_induced_iff isometry_coe.isEmbedding.isInducing).mpr
      ((sn.inv (fun x => norm_ne_zero_iff.mpr (nz x))).smul sf)
  · intro x a hx
    apply ext
    change ‖F x‖⁻¹ • F x = _
    rw [hx, norm_coe, inv_one, one_smul]

public theorem smooth_homotopy (hi : IsClosedEmbedding i) (si : Smooth n i)
    {f g : X → Sp1} (sf : Smooth n f) (sg : Smooth n g)
    {H : I × X → Sp1} (c : Continuous H)
    (h₀ : ∀ x, H (0,x) = f x) (h₁ : ∀ x, H (1,x) = g x) :
    ∃ h : ℝ × X → Sp1, Smooth n h ∧ (∀ t ≤ 0, ∀ x, h (t,x) = f x) ∧
      ∀ t ≥ 1, ∀ x, h (t,x) = g x := by
  obtain ⟨F, sF, w⟩ := approx hi si H c
  let r (z : ℝ × X) := Real.smoothTransition z.1
  have sr : Smooth n r := (Smooth.of_contDiff Real.smoothTransition.contDiff).comp smooth_fst
  let a (x) := (f x : ℍ) - F (0,x)
  let b (x) := (g x : ℍ) - F (1,x)
  let k (z : ℝ × X) := F (r z, z.2) + ((1-r z) • a z.2 + r z • b z.2)
  have sa : Smooth n a := ((smooth_coe.of_le le_top).comp sf).sub (sF.comp (smooth_const.prodMk smooth_id))
  have sb : Smooth n b := ((smooth_coe.of_le le_top).comp sg).sub (sF.comp (smooth_const.prodMk smooth_id))
  have sk : Smooth n k :=
    (sF.comp (sr.prodMk smooth_snd)).add
      (((smooth_const.sub sr).smul (sa.comp smooth_snd)).add (sr.smul (sb.comp smooth_snd)))
  have nz (z) : k z ≠ 0 := by
    let t : I := ⟨r z, Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    exact nz_add t.2 (norm_coe _) (w t z.2)
      (by simpa [a, h₀] using w 0 z.2) (by simpa [b, h₁] using w 1 z.2)
  obtain ⟨h, sh, eh⟩ := smooth_normalize sk nz
  refine ⟨h, sh, fun t ht x => eh _ _ ?_, fun t ht x => eh _ _ ?_⟩
  · simp [k, r, Real.smoothTransition.zero_of_nonpos ht, a]
  · simp [k, r, Real.smoothTransition.one_of_one_le ht, b]

public theorem smooth_homotopy_sp1
    {f g : Sp1 → Sp1} (sf : Smooth n f) (sg : Smooth n g)
    {H : I × Sp1 → Sp1} (c : Continuous H)
    (h₀ : ∀ x, H (0,x) = f x) (h₁ : ∀ x, H (1,x) = g x) :
    ∃ h : ℝ × Sp1 → Sp1, Smooth n h ∧ (∀ t ≤ 0, ∀ x, h (t,x) = f x) ∧
      ∀ t ≥ 1, ∀ x, h (t,x) = g x :=
  smooth_homotopy isometry_coe.isClosedEmbedding (smooth_coe.of_le le_top) sf sg c h₀ h₁

public theorem hopf_smooth (f : Sp1 → Sp1) (sf : Smooth n f) :
    ∃ (m : ℤ) (h : ℝ × Sp1 → Sp1),
      Smooth n h ∧ (∀ t ≤ 0, ∀ x, h (t,x) = f x) ∧ ∀ t ≥ 1, ∀ x, h (t,x) = x ^ m := by
  obtain ⟨m, ⟨H⟩⟩ := hopf ⟨f, sf.continuous⟩
  exact ⟨m, smooth_homotopy_sp1 sf (smooth_id.gzpow m)
    H.continuous H.map_zero_left H.map_one_left⟩

end Yamabe.Monopole.Sp1

end

end OAI
