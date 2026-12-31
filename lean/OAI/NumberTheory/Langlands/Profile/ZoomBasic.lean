module

public import OAI.NumberTheory.Langlands.Profile.Zoom
public import OAI.NumberTheory.Langlands.Profile.Translate
public import OAI.NumberTheory.Langlands.Profile.Jordan.JordanOps
import OAI.NumberTheory.Langlands.Profile.TranslateCont

/-! Effects of zoom and dual on signals, mass and Jordan profiles. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Set Filter _root_.MeasureTheory
open scoped Topology ENNReal NNReal

namespace Profile

open TimeGroup

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [Group G]
  [IsTopologicalGroup G] [BorelSpace G]

variable (f g : Profile G) (z : TimeGroup G)

@[simp] theorem signal_dual : f.dual.signal = f.signal.check := by
  rw [dual, signal, signal, weight_check, weight_weight]
  norm_num

theorem signal_right : (f.right z).signal =
    (Real.exp (1/2 * z.1.toAdd)).toNNReal • f.signal.right z :=
  weight_right ..

theorem signal_zoom : (f.zoom z).signal =
    (Real.exp (-1/2 * z.1.toAdd)).toNNReal • f.signal.left z := by
  apply checkOrderIso.injective
  change (f.zoom z).signal.check = check _
  rw [← signal_dual, dual_zoom, signal_right, signal_dual, check_smul, check_left]
  simp [neg_div]

variable [CompactSpace G]

theorem Jordan.dual {f : Profile G} (hf : f.Jordan) : f.dual.Jordan :=
  (hf.weight _).check

theorem Jordan.zoom {f : Profile G} (hf : f.Jordan) : (f.zoom z).Jordan :=
  (hf.left _).smul _

@[simp] theorem mass_dual : f.dual.mass = f.moment := by
  rw [dual, mass_check, ← moment_eq_mass_weight]

@[simp] theorem moment_dual : f.dual.moment = f.mass := by rw [← mass_dual, dual_dual]

set_option backward.isDefEq.respectTransparency.types false in
@[simp] theorem mass_zoom : (f.zoom z).mass = f.mass / scale z := by
  simp only [zoom, mass_smul, mass_left, div_eq_inv_mul]
  rfl

@[simp] theorem moment_zoom : (f.zoom z).moment = f.moment := by
  rw [← mass_dual, dual_zoom, mass_right, mass_dual]

set_option backward.isDefEq.respectTransparency.types false in
@[simp] theorem dist_zoom : dist (f.zoom z) (g.zoom z) = dist f g / scale z := by
  simp only [zoom, dist_smul, dist_left, div_eq_inv_mul]
  rfl

theorem continuousOn_dual {K : Set (TimeGroup G)} (hK : IsCompact K) :
    ContinuousOn dual {f | Function.support f ⊆ K} :=
  continuous_check.comp_continuousOn (continuousOn_weight _ hK)

theorem continuous_zoom {X : Type*} [TopologicalSpace X] {f : X → Profile G}
    {z : X → TimeGroup G} (hf : Continuous f) (hz : Continuous z) :
    Continuous (fun x ↦ (f x).zoom (z x)) := by
  let c : X → ℝ≥0 := fun x ↦ ⟨(scale (z x))⁻¹, inv_nonneg.mpr (scale_pos _).le⟩
  have hc : Continuous c :=
    Continuous.subtype_mk ((continuous_scale.comp hz).inv₀ fun x ↦ scale_ne_zero _) _
  exact hc.smul (continuous_left hf hz)

@[fun_prop] theorem continuous_zoom_joint :
    Continuous (fun p : Profile G × TimeGroup G ↦ p.1.zoom p.2) :=
  continuous_zoom continuous_fst continuous_snd

end Profile

end OAI.NumberTheory.Langlands
