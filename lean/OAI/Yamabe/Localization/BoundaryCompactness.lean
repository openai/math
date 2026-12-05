module

public import OAI.Yamabe.Localization.BoundaryGaugeLemmas
import OAI.Yamabe.Uhlenbeck.Compactness
import OAI.Yamabe.Uhlenbeck.Extension
import OAI.Yamabe.Manifolds.Bundle.ConfigConvergence
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity
import OAI.Yamabe.Monopole.Families
import OAI.Yamabe.Monopole.Background
import OAI.Yamabe.Monopole.ConfigurationPullback
import OAI.Yamabe.Manifolds.Bundle.ConfigSlice
public import OAI.Yamabe.Localization.CollarGluingDef
import OAI.Yamabe.Localization.BoundaryCompactnessStable
import OAI.Yamabe.Localization.LimitGauges
import OAI.Yamabe.Manifolds.HalfSpace

namespace OAI

/-!
# limiting parameter extension

Input: a family of solutions on X, in a fixed bundle B.
We have compactness in local frames at interior points from the
small-energy theorem. We have convergence already on the collar
in given local gauges.

We extend the bundle and solution to the ultralimit leaf.
This answers how local limits glue globally (up to change of bundle).
We also extend the given gauges on the collar through the missing leaf.
-/

noncomputable section

set_option autoImplicit false
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Localization.Seam.Patch.BoundaryCompactness
open Manifolds Monopole Yamabe.Uhlenbeck.Compactness Set Filter Topology

venues X E
variable [HasBoundaryCharts X ⊤] {I : Type}

private abbrev F (U : Ultrafilter I) (X : Type) := FilterLimit U.toFilter × X

variable (U : Ultrafilter I)

/-- Constant bundle. -/
private abbrev bun (B : Bundle X SpinGaugeGroup) : Bundle (F U X) SpinGaugeGroup := B.pull Prod.snd

/-- Constant equation. -/
private abbrev equation (q : Equation X) : Equation (F U X) := Equation.pack (fun _ => q)

/-- limiting parameter of configurations: initially over the live set. -/
private abbrev inputs (z : I → Configuration X) : Configuration (F U X) :=
  FilterLimit.extend₂ z 0

private abbrev gaugeInputs (v : I → X → SpinGaugeGroup) : F U X → SpinGaugeGroup :=
  FilterLimit.extend₂ v 1

variable {U} {q : Equation X} {B : Bundle X SpinGaugeGroup} {z : I → Configuration X} {L : ℝ}

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
private theorem regular_inducedBundle (hB : B.Regular ⊤) : (bun U B).Regular ⊤ :=
  hB.pull smooth_snd

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [HasBoundaryCharts X ⊤] in
private theorem eqnGood (hB : B.Regular ⊤) (hq : q.RegularBackground B.rotationBundle) :
    (equation U q).RegularBackground (bun U B).rotationBundle :=
  let h : B.rotationBundle.Regular ⊤ := hB.push SpinGaugeGroup.rot
  (Equation.regularBackground_pack_iff h).mpr (hq.regularFamily_aux h)

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [HasBoundaryCharts X ⊤] in
private theorem missUD : UniqueDiffOnLeaves (regularSlices (univ : Set (F U X))) :=
  uniqueDiffOnLeaves_of_isOpen (regularSlices_open isOpen_univ)

omit [TopologicalSpace X] [Space X] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
private theorem liveCases {s : Set (F U X)} {p : F U X} (hp : p ∈ regularSlices s) :
    ∃ i x, p = (.at i, x) := by
  rcases p with ⟨_ | ⟨i⟩, x⟩
  · exact (hp.2 rfl).elim
  · exact ⟨i, x, rfl⟩

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [HasBoundaryCharts X ⊤] in
private theorem liveSmooth (hB : B.Regular ⊤) (hz : ∀ i, CurvatureControlled q B (z i) L) :
    (bun U B).SmoothConfigOn ⊤ (inputs U z) (regularSlices univ) := by
  intro p hp
  obtain ⟨i, x, rfl⟩ := liveCases hp
  apply Bundle.SmoothConfigAt.smoothConfigWithin _ hp missUD ((regular_inducedBundle hB _).of_le le_top)
  apply xa_cloud
  exact (hz i).smooth x

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] [HasBoundaryCharts X ⊤] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
private theorem liveSolves (hz : ∀ i, CurvatureControlled q B (z i) L) :
    EqOn ((equation U q).operator (bun U B) (inputs U z)) 0 (regularSlices univ) := by
  intro p hp
  obtain ⟨i, x, rfl⟩ := liveCases hp
  rw [Equation.operator_slice]
  exact congrFun (hz i).solves x

omit [HasBoundaryCharts X ⊤] in
private theorem frameInside
    (hB : B.Regular ⊤) (hq : q.RegularBackground B.rotationBundle)
    (hz : ∀ i, CurvatureControlled q B (z i) L)
    {x : X} (hx : Inside x) :
    LimitFrame (bun U B) (inputs U z) (regularSlices univ) (.limitPoint, x) := by
  have hC : (bun U B).Regular ⊤ := regular_inducedBundle hB
  have hP : (bun U B).rotationBundle.Regular ⊤ := hC.push SpinGaugeGroup.rot
  apply localFrame (C := L) isOpen_univ (mem_univ _) hx hP.regularOn
    (eqnGood hB hq) rfl hC.regularOn (liveSmooth hB hz) (liveSolves hz)
  · intro p hp
    obtain ⟨i, y, rfl⟩ := liveCases hp
    exact (hz i).spin y
  · intro K hK _
    refine Eventually.of_forall fun i => ?_
    exact ((hz i).small K hK).trans (half_lt_self threshold_pos).le

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] in
private theorem extendWithFrames
    (hB : B.Regular ⊤) (hq : q.RegularBackground B.rotationBundle)
    (hz : ∀ i, CurvatureControlled q B (z i) L)
    (hf : ∀ x, LimitFrame (bun U B) (inputs U z) (regularSlices univ) (.limitPoint, x)) :
    ∃ D w, Extended U q B z D w := by
  have hC : (bun U B).Regular ⊤ := regular_inducedBundle hB
  have hP : (bun U B).rotationBundle.Regular ⊤ := hC.push SpinGaugeGroup.rot
  obtain ⟨D, w, hrot, hD, hw, he, ha⟩ :=
    extend_cloud isOpen_univ (fun x _ => HasBoundaryCharts.halfAt ⊤ x) hP.regularOn
      (eqnGood hB hq) rfl hC.regularOn (liveSmooth hB hz) (liveSolves hz) (fun x _ => hf x)
  refine ⟨D, w, ⟨fun p => hD p (mem_univ p), hrot,
    fun p => hw p (mem_univ p), ?_, ?_, ?_⟩⟩
  · funext x
    exact ((equation U q).operator_slice D w .limitPoint x).symm.trans (he (mem_univ _))
  · intro i
    apply Bundle.ext
    funext x y
    exact congrFun (ha (.at i, x) (FilterLimit.at_ne_limitPoint i)).1 (.at i, y)
  · intro i
    funext x
    exact (ha (.at i, x) (FilterLimit.at_ne_limitPoint i)).2

/-! ## Collar data -/

variable {V : Set X} {v : I → X → SpinGaugeGroup}

/-- The given gauges act into the constant bundle; we know convergence here. -/
private structure CollarLimit (U : Ultrafilter I)
    (B : Bundle X SpinGaugeGroup) (z : I → Configuration X) (v : I → X → SpinGaugeGroup)
    (V : Set X) (d : Configuration (F U X)) : Prop where
  gauge : ∀ i, B.GaugeOn B ⊤ (v i) V
  smooth : ∀ p : F U X, p.2 ∈ V → (bun U B).SmoothConfigAt ⊤ d p
  configuration : ∀ i x, B.act B (v i) (z i) x = d (.at i, x)

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [HasBoundaryCharts X ⊤] in
private theorem collar
    (hB : B.Regular ⊤)
    (hz : ∀ i, CurvatureControlled q B (z i) L)
    (hV : IsOpen V)
    (hv : ∀ i, B.GaugeOn B ⊤ (v i) V)
    {c : Configuration X}
    (hc : B.ConfigConvergesOn U.toFilter ⊤ (fun i => B.act B (v i) (z i)) c V) :
    ∃ d, CollarLimit U B z v V d := by
  refine ⟨FilterLimit.extend₂ (fun i => B.act B (v i) (z i)) c, ⟨hv, ?_, fun _ _ => rfl⟩⟩
  rintro ⟨_ | ⟨i⟩, x⟩ hx
  · exact hc.smoothConfigAt hV hx
  · apply xa_cloud
    have hu := ((hv i).smoothBundleMapOn x hx).smoothBundleMapAt (hV.mem_nhds hx)
    exact ((hz i).smooth x).act ((hB x).of_le le_top) ((hB x).of_le le_top)
      (hu.of_le le_top)

variable {d : Configuration (F U X)}

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] [HasBoundaryCharts X ⊤] [MeasurableSpace X] [T2Space X]
    [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
/-- Behavior of the gauges on the live set.
This holds both in the constant bundle and in the extended bundle. -/
private theorem active
    (hl : CollarLimit U B z v V d) (hV : IsOpen V)
    {D : Bundle (F U X) SpinGaugeGroup} {w : Configuration (F U X)}
    (hD : ∀ i, D.pull (Prod.mk (.at i)) = B)
    (hw : ∀ i, w ∘ Prod.mk (.at i) = z i)
    {p : F U X} (hp : p ∈ regularSlices (Prod.snd ⁻¹' V)) :
    D.SmoothBundleMapAt (bun U B) ⊤ (gaugeInputs U v) p ∧
      SpinGaugeGroup.rot (gaugeInputs U v p) = 1 ∧
      D.act (bun U B) (gaugeInputs U v) w p = d p := by
  obtain ⟨i, x, rfl⟩ := liveCases hp
  have hx : x ∈ V := hp.1
  refine ⟨?_, (hl.gauge i).rotationBundle x hx, ?_⟩
  · apply ha_cloud
    rw [hD]
    exact ((hl.gauge i).smoothBundleMapOn x hx).smoothBundleMapAt (hV.mem_nhds hx)
  · rw [Bundle.act_slice, hD, hw]
    exact hl.configuration i x

omit [FiniteDimensional ℝ E] [HasBoundaryCharts X ⊤] [MeasurableSpace X] [T2Space X] [SecondCountableTopology
    X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
private theorem frameCollar
    (hB : B.Regular ⊤)
    (hl : CollarLimit U B z v V d) (hV : IsOpen V)
    {x : X} (hx : x ∈ V) :
    LimitFrame (bun U B) (inputs U z) (regularSlices univ) (.limitPoint, x) := by
  have hC : (bun U B).Regular ⊤ := regular_inducedBundle hB
  apply frame_of_iso (k := gaugeInputs U v) (regularSlices_open isOpen_univ)
    hC.regularOn (hC _) (hl.smooth (.limitPoint, x) hx) rfl
  have hn : Prod.snd ⁻¹' V ∈ 𝓝 ((.limitPoint : FilterLimit U.toFilter), x) :=
    (hV.preimage continuous_snd).mem_nhds hx
  filter_upwards [mem_nhdsWithin_of_mem_nhds hn, self_mem_nhdsWithin] with p hp hp'
  exact active hl hV (fun _ => rfl) (fun _ => rfl) ⟨hp, hp'.2⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] in
private theorem collarInExtension
    (hB : B.Regular ⊤) (hq : q.RegularBackground B.rotationBundle)
    (hl : CollarLimit U B z v V d) (hV : IsOpen V)
    {D : Bundle (F U X) SpinGaugeGroup} {w : Configuration (F U X)}
    (hw : Extended U q B z D w) :
    ∃ k, D.GaugeOn (bun U B) ⊤ k (Prod.snd ⁻¹' V) ∧
      ∀ i x, x ∈ V → k (.at i, x) = v i x := by
  have hC : (bun U B).Regular ⊤ := regular_inducedBundle hB
  have hP : (bun U B).rotationBundle.Regular ⊤ := hC.push SpinGaugeGroup.rot
  have hs : IsOpen (Prod.snd ⁻¹' V : Set (F U X)) := hV.preimage continuous_snd
  have hu := uniqueDiffOnLeaves_of_isOpen hs
  obtain ⟨k, hk, hr, -, he⟩ := extend_iso_cloud
    hs (fun x _ => HasBoundaryCharts.halfAt ⊤ x)
    ((eqnGood hB hq).goodOn hP hu).alpha
    hw.good.regularOn hC.regularOn hw.rot rfl
    (z := w) (w := d)
    (fun p hp => (hw.smooth p).smoothConfigWithin hp hu ((hw.good p).of_le le_top))
    (fun p hp => (hl.smooth p hp).smoothConfigWithin hp hu ((hC p).of_le le_top))
    (k := gaugeInputs U v)
    (fun _ hp => (active hl hV hw.bun hw.configuration hp).1.smoothBundleMapWithin)
    (fun _ hp => (active hl hV hw.bun hw.configuration hp).2.1)
    (fun _ hp => (active hl hV hw.bun hw.configuration hp).2.2)
  exact ⟨k, ⟨hk, hr⟩, fun i x _ => he (.at i, x) (.inl (FilterLimit.at_ne_limitPoint i))⟩

/-- Extension, including extension of the given gauge on the collar. -/
public theorem extend
    (hB : B.Regular ⊤) (hq : q.RegularBackground B.rotationBundle)
    (hz : ∀ i, CurvatureControlled q B (z i) L)
    (hV : IsOpen V) (hVb : ∀ x, ¬Inside x → x ∈ V)
    (hv : ∀ i, B.GaugeOn B ⊤ (v i) V)
    {c : Configuration X}
    (hc : B.ConfigConvergesOn U.toFilter ⊤ (fun i => B.act B (v i) (z i)) c V) :
    ∃ D w, Extended U q B z D w ∧
      ∃ k, D.GaugeOn (B.pull Prod.snd) ⊤ k (Prod.snd ⁻¹' V) ∧
        ∀ i x, x ∈ V → k (.at i, x) = v i x := by
  obtain ⟨_, hl⟩ := collar (U := U) hB hz hV hv hc
  obtain ⟨D, w, hw⟩ := extendWithFrames (U := U) hB hq hz (fun x => by
    by_cases hx : Inside x
    · exact frameInside hB hq hz hx
    · exact frameCollar hB hl hV (hVb x hx))
  exact ⟨D, w, hw, collarInExtension hB hq hl hV hw⟩

end Yamabe.Localization.Seam.Patch.BoundaryCompactness

end
end OAI

namespace OAI

/-! # Boundary-relative Uhlenbeck convergence: conclusion -/

set_option autoImplicit false

namespace Yamabe.Localization.Seam.Patch.BoundaryCompactness

open Manifolds Monopole Set Filter

public theorem tiny_pos : 0 < curvatureThreshold :=
  half_pos Yamabe.Uhlenbeck.Compactness.threshold_pos

venues X E
variable {I : Type} {U : Ultrafilter I} {q : Equation X} {B : Bundle X SpinGaugeGroup}
  {z : I → Configuration X} {L : ℝ}

private theorem every [HasBoundaryCharts X ⊤]
    (hB : B.Regular ⊤) (hq : q.RegularBackground B.rotationBundle)
    (hz : ∀ i, CurvatureControlled q B (z i) L)
    {V : Set X} (hV : IsOpen V) (hVb : ∀ x, ¬Inside x → x ∈ V)
    {v : I → X → SpinGaugeGroup} (hv : ∀ i, B.GaugeOn B ⊤ (v i) V)
    {c : Configuration X} (hc : B.ConfigConvergesOn U ⊤ (fun i => B.act B (v i) (z i)) c V)
    {K : Set X} (hK : IsCompact K) :
    ∀ᶠ j in U, RelativeGaugeLimit U q B z v K j := by
  -- extend with a gauge k on V restricting to v
  obtain ⟨D, w, hDw, k, hk, hkv⟩ :=
    extend hB hq hz hV hVb hv hc
  -- over K, trivialize with prescribed boundary
  obtain ⟨g, hg⟩ :=
    trivialize hDw hV hVb hk hkv hK
  -- postcompose by a fixed inverse
  exact settles hB hq hDw hg hK

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
private theorem congSettles
    {z' : I → Configuration X} {v v' : I → X → SpinGaugeGroup}
    (hz : z =ᶠ[U] z') (hv : v =ᶠ[U] v')
    {K : Set X}
    (hh : ∀ᶠ j in U, RelativeGaugeLimit U q B z' v' K j) :
    ∀ᶠ j in U, RelativeGaugeLimit U q B z v K j := by
  filter_upwards [hv, hh] with j hvj hj
  obtain ⟨W, hW, hK, u, z₀, harr, hu⟩ := hj
  refine ⟨W, hW, hK, u, z₀, ⟨harr.gauge, ?_, harr.smooth, harr.solves⟩, ?_⟩
  · refine harr.conv.congr ?_ (fun _ _ => rfl)
    filter_upwards [hz] with i hzi
    rw [hzi]
    exact fun _ _ => rfl
  · filter_upwards [hv, hu] with i hvi hui x hx hb
    rw [hvj, hvi]
    exact hui x hx hb

private theorem totalize {A : Type} {z : I → A} {P : A → Prop}
    (h : ∀ᶠ i in U, P (z i)) :
    ∃ z' : I → A, z =ᶠ[U] z' ∧ ∀ i, P (z' i) := by
  classical
  obtain ⟨j, hj⟩ := h.exists
  refine ⟨fun i => if P (z i) then z i else z j, ?_, ?_⟩
  · filter_upwards [h] with i hi using (ite_eq_left hi).symm
  · intro i
    dsimp only
    by_cases hi : P (z i)
    · rw [ite_eq_left hi]
      exact hi
    · rw [ite_eq_right hi]
      exact hj

public theorem uhlenbeck_boundary [HasBoundaryCharts X ⊤]
    (hB : B.Regular ⊤) (hq : q.RegularBackground B.rotationBundle)
    (hz : ∀ᶠ i in U, CurvatureControlled q B (z i) L)
    {V : Set X} (hV : IsOpen V) (hVb : ∀ x, ¬Inside x → x ∈ V)
    {v : I → X → SpinGaugeGroup} (hv : ∀ᶠ i in U, B.GaugeOn B ⊤ (v i) V)
    {c : Configuration X} (hc : B.ConfigConvergesOn U ⊤ (fun i => B.act B (v i) (z i)) c V)
    {K : Set X} (hK : IsCompact K) :
    ∀ᶠ j in U, ∃ W, IsOpen W ∧ K ⊆ W ∧
      ∃ u z₀, SmoothGaugeLimit U q B z u z₀ W ∧
        ∀ᶠ i in U, ∀ x ∈ W, ¬Inside x → u i x = (v j x)⁻¹ * v i x := by
  -- Change on a U-null set to have good data for every i.
  obtain ⟨z', ez, hz'⟩ := totalize (P := fun x => CurvatureControlled q B x L) hz
  obtain ⟨v', ev, hv'⟩ := totalize (P := fun a => B.GaugeOn B ⊤ a V) hv
  exact congSettles ez ev
    (every hB hq hz' hV hVb hv' (c := c) (by
      refine hc.congr ?_ (fun _ _ => rfl)
      filter_upwards [ez, ev] with i hzi hvi
      rw [hzi, hvi]
      exact fun _ _ => rfl) hK)

public theorem uhlenbeck_interior [Boundaryless X]
    (hB : B.Regular ⊤) (hq : q.RegularBackground B.rotationBundle)
    (hz : ∀ᶠ i in U, CurvatureControlled q B (z i) L) :
    DirichletCompactOn U q B z := by
  intro K hK
  obtain ⟨j, W, hW, hKW, u, z₀, harr, _⟩ :=
    (uhlenbeck_boundary hB hq hz isOpen_empty
      (fun x hx => (hx (Boundaryless.inside x)).elim)
      (v := fun _ => 1)
      (Eventually.of_forall (fun _ => ⟨fun _ hx => hx.elim, fun _ hx => hx.elim⟩))
      (c := 0) (fun _ hx => hx.elim) hK).exists
  exact ⟨W, hW, hKW, u, z₀, harr,
    Eventually.of_forall (fun _ x _ hx => (hx (Boundaryless.inside x)).elim)⟩

end Yamabe.Localization.Seam.Patch.BoundaryCompactness

end OAI

namespace OAI

/-!
# Boundary-relative Uhlenbeck convergence

This file exports the abstract compactness theorem used
for cut manifolds and fixed pieces of varying geometry.
-/

public section

set_option autoImplicit false

namespace Yamabe.Localization.Seam.Patch

open Manifolds Monopole Set Filter

theorem curvatureThreshold_pos : 0 < curvatureThreshold :=
  BoundaryCompactness.tiny_pos

venues X E
variable {I : Type} {U : Ultrafilter I} {q : Equation X} {B : Bundle X SpinGaugeGroup}
  {z : I → Configuration X} {L : ℝ}

/-- Smooth solutions with tiny energy, bounded spinor and convergence in
local gauges near the boundary converge modulo gauge near any given compact
set. The gauges can be prescribed on the boundary, up to an initial gauge. -/
theorem Uhlenbeck [HasBoundaryCharts X ⊤]
    (hB : B.Regular ⊤) (hq : q.RegularBackground B.rotationBundle)
    (hz : ∀ᶠ i in U, CurvatureControlled q B (z i) L)
    {V : Set X} (hV : IsOpen V) (hVb : ∀ x, ¬Inside x → x ∈ V)
    {v : I → X → SpinGaugeGroup} (hv : ∀ᶠ i in U, B.GaugeOn B ⊤ (v i) V)
    {c : Configuration X} (hc : B.ConfigConvergesOn U ⊤ (fun i => B.act B (v i) (z i)) c V)
    {K : Set X} (hK : IsCompact K) :
    ∀ᶠ j in U, ∃ W, IsOpen W ∧ K ⊆ W ∧
      ∃ u z₀, SmoothGaugeLimit U q B z u z₀ W ∧
        ∀ᶠ i in U, ∀ x ∈ W, ¬Inside x → u i x = (v j x)⁻¹ * v i x :=
  BoundaryCompactness.uhlenbeck_boundary hB hq hz hV hVb hv hc hK

theorem uhlenbeck_interior [Boundaryless X]
    (hB : B.Regular ⊤) (hq : q.RegularBackground B.rotationBundle)
    (hz : ∀ᶠ i in U, CurvatureControlled q B (z i) L) :
    DirichletCompactOn U q B z :=
  BoundaryCompactness.uhlenbeck_interior hB hq hz

end Yamabe.Localization.Seam.Patch

end

end OAI
