module

public import OAI.Yamabe.Manifolds.Orientation.TopForms
public import OAI.Yamabe.Manifolds.Orientation.Basic
public import OAI.Yamabe.Manifolds.Density.UnitFrame
public import OAI.Yamabe.Manifolds.MeasuredManifold
import OAI.Yamabe.Manifolds.Density.Measure
import OAI.Yamabe.Manifolds.Alternating.TopFrame
import OAI.Yamabe.Manifolds.Bundle.AlternatingBundle

namespace OAI

/-!
# Integrals of forms on oriented manifolds
-/

public section

set_option maxSynthPendingDepth 8

open Function Filter Set Topology
open Yamabe.Fredholm
open scoped Yamabe.NormedInstances

namespace Yamabe.Manifolds

open MeasureTheory

namespace Orientation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

section

variable {X Y E F : Type*}
  [TopologicalSpace X] [Space X] [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Y] [Space Y] [Model Y F] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {o : Orientation X} {p : Orientation Y} {ω : Form X V n} {s : Set X} {f : X → Y}

theorem equivAt_density (o : Orientation X) (ω : Form X V n) (x : X) :
    (o.density ω).EquivariantAt x := by
  intro e A
  unfold density
  rw [Alternating.eval_col_comp, ← mul_smul, LinearOrientation.sgn_comp_mul_det, mul_smul]

theorem equivOn_density (o : Orientation X) (ω : Form X V n) (s : Set X) :
    (o.density ω).EquivariantOn s :=
  fun x _ => equivAt_density o ω x

theorem PreservesOrientationOn.density_pullFormWithin (hp : o.PreservesOrientationOn p f s)
    (η : Form Y V n) :
    EqOn (o.density (pullFormWithin f s η)) ((p.density η).pullWithin f s) s := by
  intro x hx
  funext e
  unfold Density.pullWithin density
  rw [(hp x hx).sgn_comp]; rfl

theorem RegularOn.density [RegularModel X 1] [FiniteDimensional ℝ E] (ho : o.RegularOn s)
    (hω : ((1 : VectorBundle X V).forms n).SmoothSectionOn 0 ω s) : (o.density ω).RegularOn s := by
  refine ⟨equivOn_density _ _ _, ?_⟩
  intro x hx e
  let fr y := ((tangentBundle X).frame x y).toContinuousLinearMap
  let a y := Alternating.pull (fr y) (ω y)
  have ha : SmoothWithin 0 a s x := hω x hx
  have hc : ContinuousWithinAt (fun y => (o x).sgn e • a y (Density.col e)) s x :=
    continuousWithinAt_const.smul (ha.continuousWithinAt.eval_const _)
  refine hc.congr_of_eventuallyEq_of_mem ?_ hx
  filter_upwards [regularWithin_iff_frame.mp (ho x hx)] with y hy
  have hp : LinearOrientation.Pos (o x) (o y) (fr y) := ⟨((tangentBundle X).frame x y).bijective, hy⟩
  change (o y).sgn (fr y ∘L e) • _ = _
  rw [hp.sgn_comp]; rfl

end

section

universe u v a b

venues.{u,v} X E (n := 1)
venues.{a,b} Y F (n := 1)

variable {o : Orientation X} {p : Orientation Y} {ω : Form X V n} {s : Set X} {f : X → Y}

theorem RegularOn.integrableForm (ho : o.RegularOn s) (hx : Module.finrank ℝ E = n)
    (hω : ((1 : VectorBundle X V).forms n).SmoothSectionOn 0 ω s) (hs : IsCompact s) :
    o.IntegrableForm s ω :=
  (ho.density hω).integrable_compact hx hs

theorem RegularOn.integrableForm_of_compact (ho : o.RegularOn s) (hx : Module.finrank ℝ E = n)
    (hω : ((1 : VectorBundle X V).forms n).SmoothSectionOn 0 ω s) (hm : MeasurableSet s)
    {K : Set X} (hK : IsCompact K) (hsub : K ⊆ s) (hsupp : ∀ x ∈ s, x ∉ K → ω x = 0) :
    o.IntegrableForm s ω := by
  refine (ho.density hω).integrable hx hm hK hsub ?_
  intro x hx
  funext e
  simp [Orientation.density, hsupp x hx.1 hx.2]

theorem Regular.integrableForm (ho : o.Regular) (hx : Module.finrank ℝ E = n)
    (hω : ((1 : VectorBundle X V).forms n).SmoothSection 0 ω) (hc : HasCompactSupport ω) :
    o.IntegrableForm univ ω :=
  RegularOn.integrableForm_of_compact ho hx (fun x _ => hω x) MeasurableSet.univ hc
    (subset_univ _) (fun _ _ hx => image_eq_zero_of_notMem_tsupport hx)

theorem Regular.integrableForm_of_compactSpace [CompactSpace X] (ho : o.Regular)
    (hx : Module.finrank ℝ E = n) (hω : ((1 : VectorBundle X V).forms n).SmoothSection 0 ω) :
    o.IntegrableForm univ ω :=
  RegularOn.integrableForm ho hx (fun x _ => hω x) isCompact_univ

/-! ### Change of variables -/

theorem PreservesOrientationOn.integrableForm_image (hp : o.PreservesOrientationOn p f s)
    (hx : Module.finrank ℝ E = n) (hy : Module.finrank ℝ F = n)
    (hs : UniqueDiffOnLeaves s) (hm : MeasurableSet s) (hf : SmoothOn 1 f s) (hi : InjOn f s)
    (η : Form Y V n) :
    p.IntegrableForm (f '' s) η ↔ o.IntegrableForm s (pullFormWithin f s η) := by
  unfold IntegrableForm
  rw [← Density.integrable_pullWithin hx hy hs hm hf hi (equivOn_density _ _ _)]
  exact ⟨fun h => h.congr hm (hp.density_pullFormWithin _).symm,
    fun h => h.congr hm (hp.density_pullFormWithin _)⟩

theorem PreservesOrientationOn.integralForm_image (hp : o.PreservesOrientationOn p f s)
    (hx : Module.finrank ℝ E = n) (hy : Module.finrank ℝ F = n)
    (hs : UniqueDiffOnLeaves s) (hm : MeasurableSet s) (hf : SmoothOn 1 f s) (hi : InjOn f s)
    (η : Form Y V n) :
    p.integralForm (f '' s) η = o.integralForm s (pullFormWithin f s η) := by
  unfold integralForm
  rw [← Density.integral_pullWithin hx hy hs hm hf hi (equivOn_density _ _ _)]
  exact Density.integral_congr hm (hp.density_pullFormWithin _).symm

theorem PreservesOrientationOn.integralForm_image_subset (hp : o.PreservesOrientationOn p f s)
    (hx : Module.finrank ℝ E = n) (hy : Module.finrank ℝ F = n)
    (hs : UniqueDiffOnLeaves s) (_hm : MeasurableSet s) (hf : SmoothOn 1 f s) (hi : InjOn f s)
    {t : Set X} (ht : t ⊆ s) (htm : MeasurableSet t)
    (η : Form Y V n) :
    p.integralForm (f '' t) η = o.integralForm t (pullFormWithin f s η) := by
  unfold integralForm
  rw [← Density.integral_pullWithin_subset hx hy hs hf ht htm (hi.mono ht)
    (equivOn_density _ _ _)]
  exact Density.integral_congr htm ((hp.density_pullFormWithin _).mono ht).symm

theorem PreservesOrientation.integralForm_image (hp : o.PreservesOrientation p f)
    (hx : Module.finrank ℝ E = n) (hy : Module.finrank ℝ F = n)
    (hf : Smooth 1 f) (hi : Injective f) (hm : MeasurableSet s) (η : Form Y V n) :
    p.integralForm (f '' s) η = o.integralForm s (pullForm f η) :=
  PreservesOrientationOn.integralForm_image_subset hp hx hy uniqueDiffOnLeaves_univ MeasurableSet.univ hf.smoothOn hi.injOn
    (subset_univ _) hm η

theorem PreservesOrientation.integralForm_range (hp : o.PreservesOrientation p f)
    (hx : Module.finrank ℝ E = n) (hy : Module.finrank ℝ F = n)
    (hf : Smooth 1 f) (hi : Injective f) (η : Form Y V n) :
    p.integralForm (range f) η = o.integralForm univ (pullForm f η) := by
  simpa only [image_univ] using hp.integralForm_image hx hy hf hi MeasurableSet.univ η

theorem PreservesOrientation.integralForm_pullForm (hp : o.PreservesOrientation p f)
    (hx : Module.finrank ℝ E = n) (hy : Module.finrank ℝ F = n)
    (hf : Smooth 1 f) (hi : Bijective f) (η : Form Y V n) :
    o.integralForm univ (pullForm f η) = p.integralForm univ η := by
  rw [← hp.integralForm_range hx hy hf hi.1, hi.2.range_eq]

end

/-! ### Vector spaces -/

theorem integralForm_eq_integral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (o : Orientation E) {μ : Measure E} {e : (Fin n → ℝ) →L[ℝ] E}
    (he : Density.UnitFrame μ e)
    {s : Set E} (hm : MeasurableSet s) (ω : Form E V n) :
    o.integralForm s ω = ∫ x in s, (o x).sgn e • ω x (Density.col e) ∂μ :=
  he.integral_eq hm (equivOn_density _ _ _)

theorem integralForm_standard
    {s : Set (Fin n → ℝ)} (hm : MeasurableSet s) (ω : Form (Fin n → ℝ) V n) :
    (const (LinearOrientation.standard n)).integralForm s ω =
      ∫ x in s, ω x (fun i => Pi.single i 1) := by
  rw [integralForm_eq_integral _ (Density.UnitFrame.id n) hm]
  simp only [const, LinearOrientation.sgn_eq_one_iff.mpr (LinearOrientation.pos_id _), one_smul]
  rfl

end Orientation

end Yamabe.Manifolds

end
end OAI

namespace OAI

public section

set_option maxSynthPendingDepth 8

open Function Filter Set Topology
open Yamabe.Fredholm
open scoped Yamabe.NormedInstances

namespace Yamabe.Manifolds

open MeasureTheory

namespace Orientation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

section

variable {X Y E F : Type*}
  [TopologicalSpace X] [Space X] [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Y] [Space Y] [Model Y F] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {o : Orientation X} {p : Orientation Y} {ω : Form X V n} {s : Set X} {f : X → Y}

end

section

universe u v a b

venues.{u,v} X E (n := 1)
venues.{a,b} Y F (n := 1)

variable {o : Orientation X} {p : Orientation Y} {ω : Form X V n} {s : Set X} {f : X → Y}

/-! ### Change of variables -/

end

/-! ### Vector spaces -/

end Orientation

end Yamabe.Manifolds

end

end OAI
