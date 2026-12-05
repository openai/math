module

public import OAI.Yamabe.Surgery.ProductGeometry.SurfacePantsData
public import OAI.Yamabe.Surgery.ProductGeometry.SurfaceCollar
public import OAI.Yamabe.Surgery.Pants.Geometry
public import OAI.Yamabe.Surgery.CoframeRegularity
public import OAI.Yamabe.Surgery.CoframeLineIdentities
public import OAI.Yamabe.Manifolds.AtlasLocalDifferential
public import OAI.Yamabe.Manifolds.Gram.Basic
public import OAI.Yamabe.Manifolds.TorusBasic
public import OAI.Yamabe.Manifolds.ProductModel

namespace OAI

/-!
Hyperbolic pants recipe via Fermi charts.
-/

set_option autoImplicit false

public section
noncomputable section
namespace Yamabe.Surgery.ProductGeometry.PantsCoframes

open Manifolds Pants Klein Filter Topology

local notation "B" => ℝ × ℝ

section charts
variable {X Y : Type}
    [TopologicalSpace X] [Space X] [Model X (B)] [RegularModel X ⊤]
    [TopologicalSpace Y] [Space Y] [Model Y (B)] [RegularModel Y ⊤]
    {f : X → Y} {g : Y → X} {x : X}

theorem inv_comp (h : LocalInverseAt ⊤ f g x) :
    (diff g (f x)).comp (diff f x) = ContinuousLinearMap.id ℝ (B) := by
  rw [← diff_comp (h.inv_smoothAt.of_le le_top) (h.smoothAt.of_le le_top),
    diff_congr (show (g ∘ f) =ᶠ[𝓝 x] id from h.left), diff_id]

theorem inv_diff (h : LocalDiffeomorphismAt ⊤ f x) : (diff f x).IsInvertible :=
  ⟨(h.of_le le_top).diffEquiv, rfl⟩

theorem pull_injective (h : LocalDiffeomorphismAt ⊤ f x) : Function.Injective
    (SurfaceCalibration.pull (diff f x)) :=
  SurfaceCalibration.pull_injective (inv_diff h)

theorem descend {P : Type} [TopologicalSpace P] [Space P] {r : P}
    (h : LocalDiffeomorphismAt ⊤ f x) {a : Y → SurfaceCalibration (B)} {b : X → SurfaceCalibration (B)}
    (he : ∀ᶠ z in 𝓝 x, SurfaceCalibration.pull (diff f z) (a (f z)) = b z)
    (hb : SurfaceCalibration.RegularAt (fun _ => b) r x) :
    SurfaceCalibration.RegularAt (fun _ => a) r (f x) := by
  obtain ⟨g,h⟩ := h
  rw [← h.left.self_of_nhds] at hb he
  apply (hb.pullFamily h.inv_smoothAt).congr
  filter_upwards [continuousAt_snd.eventually h.symm.eventually,
    continuousAt_snd.eventually (h.inv_smoothAt.continuousAt.eventually he)]
    with z hz hz'
  symm
  change SurfaceCalibration.pull _ (b (g z.2)) = _
  rw [← hz', ← SurfaceCalibration.pull_comp, inv_comp hz, SurfaceCalibration.pull_id, hz.left.self_of_nhds]

end charts

@[expose] def wrap (z : B) : Cyl := (z.1,z.2)

theorem smooth_wrap : Smooth ⊤ wrap := fun z =>
  smoothAt_id.fst.prodMk ((smooth_coe_circle z.2).comp smoothAt_id.snd)

theorem diff_wrap (z : B) : diff wrap z = ContinuousLinearMap.id ℝ (B) := by
  unfold wrap
  change diff (fun z : B => (z.1, ((fun t : ℝ => (t : UnitAddCircle)) ∘ Prod.snd) z)) z = _
  rw [diff_prodMk (show SmoothAt 1 Prod.fst z from smoothAt_id.fst) (((smooth_coe_circle z.2).of_le le_top).comp smoothAt_id.snd),
    diff_comp ((smooth_coe_circle z.2).of_le le_top) smoothAt_id.snd, diff_coe_circle,
    diff_prod1, diff_prod2]
  rfl

theorem hyper_pos (p : ℝ) : 0 < p^2 + C^2 :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos C_pos _)

private theorem regular_lift {P : Type} [TopologicalSpace P] [Space P] (r : P) (z : B) :
    SurfaceCalibration.RegularAt (fun _ (z : B) => hyper C z.1) r z := by
  apply ((hyper_regular (x := wrap z) (hyper_pos _) r).pullFamily (smooth_wrap z)).congr
  filter_upwards with y
  rw [SurfaceCalibration.pullFamily, SurfaceCalibration.pullField, diff_wrap, SurfaceCalibration.pull_id]; rfl

private theorem pull_fermi {x : Pants} {L : (B) →L[ℝ] (B)} {p : ℝ}
    (h : L.IsInvertible)
    (hg : ∀ v w, Pants.metric x (L v) (L w) =
      v.1 * w.1 / (p^2+C^2) + v.2 * w.2 * (p^2+C^2))
    (ha : ∀ v w, Pants.area x ![L v,L w] = v.1 * w.2 - v.2 * w.1) :
    SurfaceCalibration.pull L (pantsHyper x) = hyper C p := by
  have g : (Pants.metric x).pull L = (hyper C p).metric := by
    refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
    rw [hyper_g (hyper_pos _), Gram.pull_apply, hg]; ring
  have a : Alternating.pull L (Pants.area x) = (hyper C p).area := by
    rw [hyper_area (hyper_pos _)]
    ext v
    rw [show v = ![v 0,v 1] by funext i; fin_cases i <;> rfl]
    rw [Cyl.area_apply, ← ha, Alternating.pull_apply]
    congr 1
    funext i; fin_cases i <;> rfl

  rw [pantsHyper, SurfaceCalibration.pull_flat h, g, a, Alternating.pull_zero]
  exact SurfaceCalibration.flat_eq_ofFrame _ _ _

theorem pantsHyper_regular {P : Type} [TopologicalSpace P] [Space P] (r : P) (x : Pants) :
    SurfaceCalibration.RegularAt (fun _ => pantsHyper) r x := by
  obtain ⟨f,z,rfl,he⟩ := exists_fermiChart x
  apply descend he.self_of_nhds.la _ (regular_lift r z)
  filter_upwards [he] with z hz
  exact pull_fermi (inv_diff hz.la) hz.metric_eq hz.area_eq

theorem pantsHyper_rep (x : Pants) : (pantsHyper x).Representable :=
  (pantsHyper_regular (0 : ℝ) x).rep

theorem pantsHyper_flat (x : Pants) : (pantsHyper x).Flat :=
  SurfaceCalibration.flat_flat _ _ _ _

theorem pantsHyper_cuff (i : Fin 3) {z : Cyl} (hz : |z.1| < width) :
    SurfaceCalibration.pull (diff (cuff i) z) (pantsHyper (cuff i z)) = hyper C z.1 :=
  pull_fermi (inv_diff (cuff_invLocalDiffeomorphismAt i hz).localDiffeomorphismAt) (metric_cuff i hz) (area_cuff i hz)

theorem pantsHyper_seamChart (i : Fin 3) {z : B} (hz : z ∈ seamDomain) :
    SurfaceCalibration.pull (diff (seamChart i) z) (pantsHyper (seamChart i z)) = hyper C z.1 :=
  let h := seamChart_fermiChart i hz
  pull_fermi (inv_diff h.la) h.metric_eq h.area_eq

theorem metric_nonneg (x : Pants) (v : B) : 0 ≤ Pants.metric x v v :=
  (pantsHyper_rep x).nonneg v

theorem sign (σ : Equiv.Perm (Fin 3)) (b : Bool) {s : ℤ}
    (hs : (s : ℝ) = (if b then -1 else 1) * sg σ) :
    s = 1 ∨ s = -1 := by
  have : (s : ℝ) = 1 ∨ (s : ℝ) = -1 := by
    rw [hs, sg]; split_ifs <;> norm_num
  exact_mod_cast this

theorem pantsHyper_symm (σ : Equiv.Perm (Fin 3)) (b : Bool) {s : ℤ}
    (hs : (s : ℝ) = (if b then -1 else 1) * sg σ) (x : Pants) :
    SurfaceCalibration.pull (diff (symm σ b) x) (pantsHyper (symm σ b x)) =
      SurfaceCalibration.signed s (pantsHyper x) := by
  apply SurfaceCalibration.Flat.ext ((pantsHyper_flat _).pull _) ((pantsHyper_flat _).signed _)
    ((pantsHyper_rep _).pull _) ((pantsHyper_rep _).signed _)
  · refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_; rw [SurfaceCalibration.g_pull, SurfaceCalibration.g_signed]
    exact metric_symm σ b x v w
  · simp [pantsHyper, SurfaceCalibration.flat]
  · simp [pantsHyper, SurfaceCalibration.flat]
  · rw [SurfaceCalibration.area_pull]
    ext v
    rw [show v = ![v 0,v 1] by funext i; fin_cases i <;> rfl, Alternating.pull_apply]
    have vec (L : (B) →L[ℝ] (B)) : (fun i => L (![v 0,v 1] i)) = ![L (v 0),L (v 1)] := by
      funext i; fin_cases i <;> rfl
    rw [vec]
    rcases sign σ b hs with rfl | rfl <;>
      simpa [pantsHyper, ← hs] using area_symm σ b x (v 0) (v 1)

end Yamabe.Surgery.ProductGeometry.PantsCoframes

end
end
end OAI

namespace OAI

/-!
The static recipe overwrites each cuff band of the hyperbolic recipe.
Within `convertWidth` this gives exact cusps; outside twice that the
recipe is unchanged. Uniform metric comparison after paying boundary
distance squared.
-/

set_option autoImplicit false

public section
noncomputable section
namespace Yamabe.Surgery.ProductGeometry.PantsCoframes

open Manifolds Pants Klein Filter Topology

variable {x : Pants}

theorem conv_width : 0 ≤ convertWidth := by norm_num [convertWidth]

theorem conv_ok (p : ℝ) (hp : 0 < p) :
    Profile.Valid (Converted.U 0) (Converted.V 0) p :=
  converted_ok conv_width (Or.inr hp.ne')

theorem static_band {i : Fin 3} (h : x ∈ band i) :
    pantsStatic x = SurfaceCalibration.pull (diff (inverseCollar i) x) (converted 0 x.boundary) := by
  have e := Exists.intro i h (p := fun j => x ∈ band j)
  have eq : e.choose = i :=
    by_contra fun hn => Set.disjoint_left.mp (disjoint_band _ _ hn) e.choose_spec h
  rw [pantsStatic, dite_eq_left e, eq]

theorem cuffInv_1 {i : Fin 3} (h : x ∈ band i) :
    (inverseCollar i x).1 = x.boundary :=
  (inverseCollar_fst _ _ h).trans (boundary_band _ _ h).symm

theorem cuffInv_localDiffeomorphismAt {i : Fin 3} (h : x ∈ band i) :
    LocalInverseAt ⊤ (inverseCollar i) (cuff i) x := by
  simpa only [cuff_inverseCollar _ _ h] using
    (cuff_invLocalDiffeomorphismAt i (inverseCollar_width _ _ h)).symm

theorem hyper_band {i : Fin 3} (h : x ∈ band i) :
    pantsHyper x = SurfaceCalibration.pull (diff (inverseCollar i) x) (hyper C x.boundary) := by
  rw [← cuffInv_1 h, ← pantsHyper_cuff i (inverseCollar_width _ _ h), ← SurfaceCalibration.pull_comp,
    inv_comp (cuffInv_localDiffeomorphismAt h), SurfaceCalibration.pull_id, cuff_inverseCollar _ _ h]

theorem pantsStatic_cuff (i : Fin 3) {z : Cyl} (hz : |z.1| < width) :
    SurfaceCalibration.pull (diff (cuff i) z) (pantsStatic (cuff i z)) = converted 0 z.1 := by
  rw [static_band (cuff_mem_band i hz), boundary_cuff i hz, ← SurfaceCalibration.pull_comp,
    inv_comp (cuff_invLocalDiffeomorphismAt i hz), SurfaceCalibration.pull_id]

theorem pantsStatic_hyper (h : 2*convertWidth ≤ x.boundary) :
    pantsStatic x = pantsHyper x := by
  by_cases e : ∃ i, x ∈ band i
  · obtain ⟨i,hi⟩ := e
    rw [static_band hi, converted_hyper conv_width (h.trans (le_abs_self _)), hyper_band hi]
  · rw [pantsStatic, dite_eq_right e]

theorem pantsStatic_flat (x : Pants) : (pantsStatic x).Flat := by
  unfold pantsStatic; split
  · exact profile_flat.pull _
  · exact pantsHyper_flat x

theorem pantsStatic_rep (x : Pants) : (pantsStatic x).Representable := by
  unfold pantsStatic; split
  · exact profile_rep.pull _
  · exact pantsHyper_rep x

theorem pantsStatic_area (h : 0 < x.boundary) :
    (pantsStatic x).area = Pants.area x := by
  change _ = (pantsHyper x).area
  by_cases e : ∃ i, x ∈ band i
  · obtain ⟨i,hi⟩ := e
    rw [static_band hi, hyper_band hi, SurfaceCalibration.area_pull, SurfaceCalibration.area_pull, converted,
      profile_area (conv_ok _ h).pos, hyper_area (hyper_pos _)]
  · rw [pantsStatic, dite_eq_right e]

theorem pantsStatic_regular {P : Type} [TopologicalSpace P] [Space P] (r : P)
    (h : 0 < x.boundary) :
    SurfaceCalibration.RegularAt (fun _ => pantsStatic) r x := by
  rcases lt_or_ge x.boundary width with hx | hx
  · obtain ⟨i,hi⟩ := boundary_exists_band x hx
    have reg : SurfaceCalibration.RegularAt (fun _ (z : Cyl) => converted 0 z.1) r (inverseCollar i x) :=
      profile_regular (conv_ok _ (by rwa [cuffInv_1 hi])) r
    apply (reg.pullFamily (cuffInv_localDiffeomorphismAt hi).smoothAt).congr
    filter_upwards [continuousAt_snd.eventually ((isOpen_band i).mem_nhds hi)]
      with z hz
    simp only [SurfaceCalibration.pullFamily, SurfaceCalibration.pullField, static_band hz, cuffInv_1 hz]
  · have hb : 2*convertWidth < x.boundary := lt_of_lt_of_le (by norm_num [width, convertWidth]) hx
    apply (pantsHyper_regular r x).congr
    filter_upwards [continuousAt_snd.eventually
      (continuous_boundary.continuousAt.eventually (lt_mem_nhds hb))]
      with z hz
    exact pantsStatic_hyper (le_of_lt hz)

private theorem metric_compare {p u K B : ℝ} (hp : |p| ≤ 1) (hK : 0 < K)
    (hu : K⁻¹ ≤ u) (hpu : p^2*u ≤ K) (kb : K ≤ B) (hB : K*(1+C^2) ≤ B)
    (a b : ℝ) :
    p^2 * (u * a * a + u⁻¹ * b * b) ≤
      B * ((p^2+C^2)⁻¹ * a * a + (p^2+C^2) * b * b) := by
  have hp' : p^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hp 2
  have h₂ : u⁻¹ ≤ K :=
    (inv_le_comm₀ ((inv_pos.mpr hK).trans_le hu) hK).mpr hu
  calc
    _ = (p^2*u)*a^2 + (u⁻¹*p^2)*b^2 := by ring
    _ ≤ (B*(p^2+C^2)⁻¹)*a^2 + (B*(p^2+C^2))*b^2 := by
      apply add_le_add
      · refine mul_le_mul_of_nonneg_right (hpu.trans ?_) (sq_nonneg _)
        rw [← div_eq_mul_inv, le_div_iff₀ (hyper_pos _)]
        exact (mul_le_mul_of_nonneg_left (by gcongr) hK.le).trans hB
      · gcongr
        · exact (hK.trans_le kb).le
        · exact h₂.trans kb
        · exact le_add_of_nonneg_right (sq_nonneg _)
    _ = _ := by ring

theorem pantsStatic_bounds : ∃ K : ℝ, 1 ≤ K ∧ ∀ x : Pants, 0 < x.boundary →
    let a := pantsStatic x
    K⁻¹ ≤ a.weight ∧ a.weight ≤ K ∧ UnitBallBound a.metric K a.logDerivative ∧
      ∀ v, x.boundary^2 * a.metric v v ≤ K * Pants.metric x v v := by
  obtain ⟨K,hK,h⟩ := converted_bounds
  obtain ⟨D,hD⟩ := isCompact_core.bddAbove_image
    ((continuous_boundary.pow 2).continuousOn)
  let B := max (max K D) (K*(1+C^2))
  have kb : K ≤ B := le_max_of_le_left (le_max_left _ _)
  have db : D ≤ B := le_max_of_le_left (le_max_right _ _)
  have hb : 1 ≤ B := hK.trans kb
  have bk := inv_anti₀ (zero_lt_one.trans_le hK) kb
  refine ⟨B,hb,?_⟩
  intro x hx
  dsimp only
  by_cases e : ∃ i, x ∈ band i
  · obtain ⟨i,hi⟩ := e
    have hp : |x.boundary| ≤ 1 := by
      rw [← cuffInv_1 hi]
      exact (inverseCollar_width _ _ hi).le.trans (by norm_num [width])
    obtain ⟨hu,hpu,hq₁,hq₂,_,_,hs⟩ := h 0 _ le_rfl conv_width (Or.inr hx.ne') hp
    rw [static_band hi]
    have up := (conv_ok _ hx).pos
    refine ⟨bk.trans hq₁,hq₂.trans kb,?_,?_⟩

    · intro v hv
      have t : UnitBallBound (converted 0 x.boundary).metric K (converted 0 x.boundary).logDerivative :=
        profile_l_bound up hs
      exact (t ((diff (inverseCollar i) x) ∘ v) hv).trans kb
    · intro v
      change _ ≤ B * (pantsHyper x).metric v v
      rw [hyper_band hi, SurfaceCalibration.g_pull, SurfaceCalibration.g_pull, Gram.pull_apply, Gram.pull_apply,
        hyper_g (hyper_pos _), converted, profile_g up]
      exact metric_compare hp (zero_lt_one.trans_le hK) hu hpu kb (le_max_right _ _) _ _
  · have hh : x.boundary^2 ≤ D :=
      hD (Set.mem_image_of_mem _ ((core_boundary x).mpr hx.le))
    rw [pantsStatic, dite_eq_right e]
    refine ⟨inv_le_one_of_one_le₀ hb,hb,?_,?_⟩
    · intro v _
      change ‖(0 : ℝ)‖ ≤ B
      rw [norm_zero]
      exact zero_le_one.trans hb
    · intro v
      exact mul_le_mul_of_nonneg_right (hh.trans db) (metric_nonneg x v)

end Yamabe.Surgery.ProductGeometry.PantsCoframes

end

end

end OAI
