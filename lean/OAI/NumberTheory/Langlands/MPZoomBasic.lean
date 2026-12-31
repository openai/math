module

public import OAI.NumberTheory.Langlands.MPZoom
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMass
public import OAI.NumberTheory.Langlands.Profile.ZoomBasic

/-! Effect of zoom on multi-profile masses and distances. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter _root_.MeasureTheory
open scoped Topology ENNReal NNReal

namespace MP

open Langlands

open Langlands.TimeGroup

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [Group G]
  [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]
  {ι : Type*}


variable (f g : MP G ι) (z : TimeGroup G)

@[simp] theorem mass_zoom : (f.zoom z).mass = f.mass / scale z := by
  simp [Finsupp.mass, Finsupp.sum, Finset.sum_div]

@[simp] theorem moment_zoom : (f.zoom z).moment = f.moment := by
  simp [Finsupp.moment, Finsupp.sum]

@[simp] theorem dist_zoom : dist (f.zoom z) (g.zoom z) = dist f g / scale z := by
  simp only [dist_eq_mass_sub_add, ← zoom_sub, mass_zoom, add_div]

theorem _root_.OAI.NumberTheory.Langlands.Finsupp.Jordan.zoom {f : MP G ι} (hf : f.Jordan) :
    (f.zoom z).Jordan :=
  fun i ↦ (hf i).zoom z

theorem continuous_const_zoom : Continuous f.zoom := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hd : (fun w ↦ dist (f.zoom w) (f.zoom z)) =
      (fun w ↦ ∑ i ∈ f.support, dist ((f i).zoom w) ((f i).zoom z)) :=
    funext fun w ↦ dist_eq_sum (by simp) (by simp)
  rw [hd]
  have h : Continuous (fun w ↦ ∑ i ∈ f.support, dist ((f i).zoom w) ((f i).zoom z)) := by
    fun_prop
  simpa using h.tendsto z

@[fun_prop] theorem continuous_zoom_joint :
    Continuous (fun p : MP G ι × TimeGroup G ↦ p.1.zoom p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_iff_dist_tendsto_zero.mpr
  let D (q : MP G ι × TimeGroup G) := dist q.1 p.1 / scale q.2 +
    dist (p.1.zoom q.2) (p.1.zoom p.2)
  have hD : Continuous D :=
    ((continuous_fst.dist continuous_const).div (continuous_scale.comp continuous_snd)
      (fun _ ↦ scale_ne_zero _)).add
      (((continuous_const_zoom p.1).comp continuous_snd).dist continuous_const)
  have hDp : D p = 0 := by simp [D]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun q ↦ ?_) (hDp ▸ hD.tendsto p)
  unfold D
  rw [← dist_zoom]
  exact dist_triangle ..

end MP

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
