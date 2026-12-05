module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Convex.Basic

namespace OAI

/-!
# Homotopies used with Thom classes
-/

namespace Yamabe.Cohomology.AlexanderSpanier.ThomCocycle

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X : Type*} [TopologicalSpace X]

/-- Straight homotopy from f to g near the zero set. By truncating
the displacement outside a neighbourhood one obtains a global
homotopy with no zeros moving off the original support. -/
public lemma near_homotopy (f g : C(X, E))
    (ho : ∀ x, f x = 0 → (fun y ↦ g y - f y) =o[𝓝 x] f) :
    ∃ h : C(unitInterval × X, E), (∀ x, h (0, x) = f x) ∧
      (∀ x, f x = 0 → (fun y ↦ h (1, y)) =ᶠ[𝓝 x] g) ∧
      (∀ t x, h (t, x) = 0 → f x = 0) := by
  let d := fun x ↦ g x - f x
  have dc : Continuous d := g.continuous.sub f.continuous
  let w := fun x ↦ max 1 (2 * ‖d x‖ / ‖f x‖)
  have wpos (x) : 0 < w x := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have we x (hx : f x = 0) : w =ᶠ[𝓝 x] (fun _ ↦ 1) := by
    filter_upwards [(ho x hx).def (by norm_num : (0 : ℝ) < 2⁻¹)] with y hy
    refine max_eq_left ?_
    by_cases hfy : f y = 0
    · simp [hfy]
    · rw [div_le_iff₀ (norm_pos_iff.mpr hfy)]
      dsimp [d]
      linarith only [hy]

  have wc : Continuous w := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : f x = 0
    · exact continuousAt_const.congr (we x hx).symm
    · exact continuousAt_const.max
        ((continuousAt_const.mul dc.norm.continuousAt).div f.continuous.norm.continuousAt
          (norm_ne_zero_iff.mpr hx))
  let h : C(unitInterval × X, E) := ⟨fun p ↦ f p.2 + ((p.1:ℝ) / w p.2) • d p.2,
    (f.continuous.comp continuous_snd).add
      (((continuous_subtype_val.comp continuous_fst).div (wc.comp continuous_snd)
        (fun _ ↦ (wpos _).ne')).smul (dc.comp continuous_snd))⟩
  refine ⟨h, fun x ↦ by simp [h], fun x hx ↦ ?_, ?_⟩
  · filter_upwards [we x hx] with y hy
    change f y + (1 / w y) • d y = _
    rw [hy, div_one, one_smul]
    exact add_sub_cancel (f y) (g y)
  intro t x h0
  by_contra hx
  have p := norm_pos_iff.mpr hx
  have hd : 2 * ‖d x‖ ≤ w x * ‖f x‖ :=
    (div_le_iff₀ p).mp (le_max_right _ _)
  change f x + ((t:ℝ) / w x) • d x = 0 at h0
  have hz : ‖f x‖ = ‖(t:ℝ) / w x‖ * ‖d x‖ := by
    rw [← norm_smul, eq_neg_of_add_eq_zero_right h0, norm_neg]
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg t.2.1 (wpos _).le),
    div_mul_eq_mul_div, eq_div_iff (wpos _).ne'] at hz

  linarith only [hz, hd, mul_pos p (wpos x), mul_le_mul_of_nonneg_right t.2.2 (norm_nonneg (d x))]

/-- Given open convex U containing x, and K compact, expand centered at
x until the image of U covers K; compact sets in U pull back through
the isotopy in a compact subset of U. -/
public lemma expanding_homotopy {U : Set E} (ho : IsOpen U)
    (hc : Convex ℝ U) {x : E} (hx : x ∈ U) {K : Set E} (hK : IsCompact K) :
    ∃ h : C(unitInterval × E, E), (∀ y, h (0, y) = y) ∧
      (∃ L, IsCompact L ∧ L ⊆ U ∧ ∀ y, h (1, y) ∈ K → y ∈ L) ∧
      ∀ M, IsCompact M → M ⊆ U →
        ∃ L, IsCompact L ∧ L ⊆ U ∧ ∀ t y, h (t, y) ∈ M → y ∈ L := by
  let f : ℝ × E → E := fun p ↦ p.1 • (p.2 - x) + x
  have fc : Continuous f :=
    (continuous_fst.smul (continuous_snd.sub continuous_const)).add continuous_const
  have f0 : ({0} : Set ℝ) ×ˢ K ⊆ f ⁻¹' U := by
    rintro ⟨y,z⟩ ⟨(rfl : y = 0), _⟩
    simpa only [mem_preimage, f, zero_smul, zero_add]
  obtain ⟨V, W, hVo, _, hV, hW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton hK (ho.preimage fc) f0
  obtain ⟨r, rpos, hr⟩ : ∃ r : ℝ, 0 < r ∧ r ∈ V ∩ Iic 1 :=
    (Eventually.and (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin) (mem_nhdsWithin_of_mem_nhds
      (inter_mem (hVo.mem_nhds (hV rfl)) (Iic_mem_nhds zero_lt_one))) :
        ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r ∈ V ∩ Iic 1).exists

  have r1 : r ≤ 1 := hr.2
  let q (t : unitInterval) := 1 - (1 - r)*(t:ℝ)
  have qc : Continuous q := by unfold q; fun_prop
  have qp (t) : 0 < q t := by
    unfold q
    have : (1-r)*(t:ℝ) ≤ (1-r)*1 :=
      mul_le_mul_of_nonneg_left t.2.2 (sub_nonneg.mpr r1)
    linarith only [this,rpos]
  have q1 (t) : q t ≤ 1 :=
    sub_le_self _ (mul_nonneg (sub_nonneg.mpr r1) t.2.1)
  let h : C(unitInterval × E, E) :=
    ⟨fun p ↦ f ((q p.1)⁻¹, p.2), fc.comp
      (((qc.inv₀ (fun _ ↦ (qp _).ne')).comp continuous_fst).prodMk continuous_snd)⟩
  have inv t y : f (q t, h (t, y)) = y := by
    change q t • (((q t)⁻¹ • (y - x) + x) - x) + x = _
    rw [add_sub_cancel_right, smul_inv_smul₀ (qp t).ne', sub_add_cancel]
  refine ⟨h, fun y ↦ ?_, ?_, ?_⟩
  · simp [h, f, q]

  · have e : q 1 = r := by simp [q]
    refine ⟨f '' ({r} ×ˢ K), (isCompact_singleton.prod hK).image fc,
      ?_, fun y hy ↦ ⟨(q 1, h (1,y)), ⟨e,hy⟩, inv 1 y⟩⟩
    rintro _ ⟨⟨s,z⟩, ⟨(rfl : s = r), hz⟩, rfl⟩
    exact hVW (show (s,z) ∈ _ from ⟨hr.1,hW hz⟩)
  · intro M hM hMU
    refine ⟨f '' (Icc 0 1 ×ˢ M), (isCompact_Icc.prod hM).image fc,
      ?_, fun t y hy ↦ ⟨(q t, h (t,y)), ⟨⟨(qp t).le, q1 t⟩,hy⟩, inv t y⟩⟩
    rintro _ ⟨⟨s,z⟩, ⟨hs,hz⟩, rfl⟩
    have e : f (s,z) = s • z + (1-s) • x := by
      change s • (z - x) + x = _
      rw [smul_sub, sub_smul, one_smul]
      abel
    rw [e]
    exact hc (hMU hz) hx hs.1 (sub_nonneg.mpr hs.2) (add_sub_cancel _ _)

end Yamabe.Cohomology.AlexanderSpanier.ThomCocycle

end OAI
