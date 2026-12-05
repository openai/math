module

public import OAI.Yamabe.Localization.SignPull
public import OAI.Yamabe.Monopole.AlmostKahlerValidDef
import OAI.Yamabe.Manifolds.Alternating.Basic
import OAI.Yamabe.Manifolds.AtlasLocalDifferential
import OAI.Yamabe.Manifolds.Form.Pullback
import OAI.Yamabe.Monopole.AlmostKahlerValid
import OAI.Yamabe.Monopole.AlmostKahlerTorsion
import OAI.Yamabe.Localization.SignBranches

namespace OAI

/-!
# Continuity of plotted sign signals up to a cut
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

noncomputable section

namespace Yamabe.Localization.Sign

open Manifolds Monopole Set Filter
open scoped Topology Yamabe.NormedInstances

venues X E
venues Y F

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [MeasurableSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y]
    [FiniteDimensional ℝ F] in
public theorem plotWithin
    {g : Riemannian Y} {a : Y → TwistedAlmostKahler F} {o : Orientation Y}
    {f : Y → Alternating F ℝ 2 → ℝ} {s e : Y → ℝ}
    (h : SignTest g univ (fun y => (a y).axis) f s e)
    {K : Set X} {x : X} {q : X → Y} {w : Form X ℝ 2}
    (hv : TwistedAlmostKahler.Valid o g a (q x))
    (hx : x ∈ K) (hq : LocalDiffeomorphismAt ⊤ q x)
    (hw : ((1 : VectorBundle X ℝ).forms 2).SmoothSectionAt ⊤ w x)
    (ha : ∀ᶠ y in 𝓝[K] x, w y ∈ Alternating.pull (diff q y) '' (a (q y)).axis) :
    ContinuousWithinAt (fun y => f (q y) (Alternating.pull (diff q y).inverse (w y))) K x := by
  obtain ⟨θ, α, hp⟩ := hv
  let ω : Form Y ℝ 2 := fun y => TwistedAlmostKahler.omega (θ y)
  have hω : ((1 : VectorBundle Y ℝ).forms 2).SmoothSectionAt ⊤ ω (q x) := hp.va_omega
  have haxis : ∀ᶠ y in 𝓝 (q x), (a y).axis = {ω y, -(ω y)} :=
    hp.local_match.mono fun y hy => by rw [hy.data]; exact TwistedAlmostKahler.axis_ofFrame ..
  have hmem : ∀ᶠ y in 𝓝 (q x), ω y ∈ (a y).axis :=
    haxis.mono fun _ hy => hy.symm ▸ mem_insert _ _
  have hc : ContinuousWithinAt (fun y => f (q y) (ω (q y))) K x :=
    ((h.eval _ trivial ω hω hmem).1.continuousAt.comp hq.continuousAt).continuousWithinAt
  let v := pullForm q ω
  have hv : ((1 : VectorBundle X ℝ).forms 2).SmoothSectionAt ⊤ v x := hω.pullForm_one (hq.smoothAt.of_le le_top)
  have hinv : ∀ᶠ y in 𝓝 x, Alternating.pull (diff q y).inverse (v y) = ω (q y) := by
    filter_upwards [hq.eventually] with y hy
    change Alternating.pull _ (Alternating.pull _ _) = _
    have hd : (diff q y).IsInvertible := ⟨(hy.of_le le_top).diffEquiv, rfl⟩
    rw [← Alternating.pull_comp, hd.self_comp_inverse, Alternating.pull_id]
  have h0 : v x ≠ -(v x) := by
    have hne : ω (q x) ≠ 0 := TwistedAlmostKahler.omega_ne_zero _ hp.local_match.self_of_nhds.inv
    apply ne_neg_of_ne_zero
    exact fun he => hne (by rw [← hinv.self_of_nhds, he, Alternating.pull_zero])
  have hbr : ∀ᶠ y in 𝓝[K] x, w y = v y ∨ w y = -v y := by
    filter_upwards [ha, hq.continuousAt.continuousWithinAt.eventually haxis] with y hy he
    rw [he, image_pair, Alternating.pull_neg] at hy
    exact hy
  have hinvw := hinv.filter_mono (nhdsWithin_le_nhds (s := K))
  rcases branches nhdsWithin_le_nhds hw hv h0 hbr with he | he
  · refine hc.congr_of_eventuallyEq_of_mem ?_ hx
    filter_upwards [he, hinvw] with y hy hi
    rw [hy, hi]
  · refine hc.neg.congr_of_eventuallyEq_of_mem ?_ hx
    filter_upwards [he, hinvw, hq.continuousAt.continuousWithinAt.eventually hmem] with y hy hi hm
    rw [hy, Alternating.pull_neg, hi]
    exact h.neg _ trivial _ hm

end Yamabe.Localization.Sign

end
end OAI

namespace OAI

/-!
# Continuity of plotted sign signals up to a cut
-/

set_option autoImplicit false

namespace Yamabe.Localization

open Manifolds Set Filter MeasureTheory
open scoped Topology Yamabe.NormedInstances

open Monopole

venues X E
venues Y F

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ F] [MeasurableSpace Y]
    [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] in
/-- Continuity up to a cut: compatibility of the local axis lift with the target axis
is assumed only within `K`. -/
public theorem SignTest.plotWithin
    {g : Riemannian Y} {a : Y → TwistedAlmostKahler F} {o : Orientation Y}
    {f : Y → Alternating F ℝ 2 → ℝ} {s e : Y → ℝ}
    (h : SignTest g univ (fun y => (a y).axis) f s e)
    {K : Set X} {x : X} {q : X → Y} {w : Form X ℝ 2}
    (hv : TwistedAlmostKahler.Valid o g a (q x))
    (hx : x ∈ K) (hq : LocalDiffeomorphismAt ⊤ q x)
    (hw : ((1 : VectorBundle X ℝ).forms 2).SmoothSectionAt ⊤ w x)
    (ha : ∀ᶠ y in 𝓝[K] x, w y ∈ Alternating.pull (diff q y) '' (a (q y)).axis) :
    ContinuousWithinAt (fun y => f (q y) (Alternating.pull (diff q y).inverse (w y))) K x :=
  Sign.plotWithin h hv hx hq hw ha

end Yamabe.Localization

end OAI
