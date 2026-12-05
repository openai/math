module

public import OAI.Yamabe.Localization.CollarGluingDef
public import OAI.Yamabe.Localization.CylinderEdges
public import OAI.Yamabe.TorusCap.Boundary.CollarEquations
public import OAI.Yamabe.Manifolds.Tube.Covers
import OAI.Yamabe.Localization.BoundaryCompactness
import OAI.Yamabe.TorusCap.Boundary.TemporalGaugeCompact

namespace OAI

/-!
# Compactness for boundary pairs

Use temporal gauges for compactness near the seam, then boundary-relative
Uhlenbeck on each side.
-/

set_option autoImplicit false
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Localization.Seam.Patch.PairCompactness

open Manifolds Monopole TorusCap TorusCap.Boundary Set Filter

venues X E
venues X' E'
variable [HasBoundaryCharts X ⊤] [HasBoundaryCharts X' ⊤]
  {t : Tube X Tor3} {t' : Tube X' Tor3}
  {B : FramedBundle X Tor3 SpinGaugeGroup} {B' : FramedBundle X' Tor3 SpinGaugeGroup}
  {q : Equation X} {q' : Equation X'}

private theorem one {I : Type} {U : Ultrafilter I} {L : ℝ}
    (hR : Collar.CollarCompatible t B q) (hc : t.Covers)
    {z : I → Configuration X}
    (hz : ∀ᶠ i in U, CurvatureControlled q B.bundle (z i) L)
    (hs : TemporalGauge.SeamConv t B U ⊤ z) :
    DirichletCompactOn U q B.bundle z := by
  intro K hK
  obtain ⟨V, v, _, hV, hVS, -, hv, hconv⟩ := hs
  have hs (x) (hx : ¬ Inside x) : x ∈ t.seam := (hc x).resolve_left hx
  -- patch
  have h := Patch.Uhlenbeck hR.bundle.regular_bundle hR.validEquation hz hV (fun x hx => hVS (hs x hx))
    (v := v) (hv.mono fun _ hi => hi.1) hconv hK
  -- still Dirichlet on boundary
  obtain ⟨j, hvj, W, hW, hKW, u, z₀, harr, hu⟩ := (hv.and h).exists
  refine ⟨W, hW, hKW, u, z₀, harr, ?_⟩
  filter_upwards [hv, hu] with i hvi hui x hx hb
  rw [hui x hx hb]
  obtain ⟨y, rfl⟩ := hs x hb
  rw [hvj.2.1 y, hvi.2.1 y, inv_mul_cancel]

public theorem compact_pair {I : Type} {U : Ultrafilter I}
    {z : I → Configuration X} {z' : I → Configuration X'}
    {L ρ : ℝ} {tx : Bool} {φ : TorusAngles} {θ : I → TorusAngles}
    (hR : Collar.CollarCompatible t B q)
    (hs : t.side = .neg) (hw : 1 / 8 < t.width) (hc : t.Covers)
    (hR' : Collar.CollarCompatible t' B' q')
    (hs' : t'.side = .pos) (hw' : 1 / 8 < t'.width) (hc' : t'.Covers)
    {K : Set TorusAngles} (hK : IsCompact K)
    (hz : ∀ᶠ i in U,
      CurvatureControlled q B.bundle (z i) L ∧ CurvatureControlled q' B'.bundle (z' i) L ∧
      θ i ∈ K ∧ ∃ h u v, BoundaryConditions tx φ (θ i) h u v ρ t B (z i) t' B' (z' i)) :
    DirichletCompactOn U q B.bundle z ∧ DirichletCompactOn U q' B'.bundle z' := by
  obtain ⟨hc1, hc2⟩ := TemporalGauge.compact_edges le_top hR hs hw hR' hs' hw' hK
    (z := z) (z' := z') (l := U) (tx := tx) (φ := φ) (θ := θ) (ρ := ρ)
    (hz.mono fun _ hi =>
      ⟨hi.1.smooth, hi.1.solves, hi.2.1.smooth, hi.2.1.solves, hi.2.2⟩)
  exact ⟨one hR hc (hz.mono fun _ hi => hi.1) hc1,
    one hR' hc' (hz.mono fun _ hi => hi.2.1) hc2⟩

end Yamabe.Localization.Seam.Patch.PairCompactness

end OAI

namespace OAI

/-! # Compactness for boundary pairs -/

public section

set_option autoImplicit false

namespace Yamabe.Localization.Seam.Patch

open Manifolds Monopole TorusCap TorusCap.Boundary Set Filter

venues X E
venues X' E'
variable [HasBoundaryCharts X ⊤] [HasBoundaryCharts X' ⊤]
  {t : Tube X Tor3} {t' : Tube X' Tor3}
  {B : FramedBundle X Tor3 SpinGaugeGroup} {B' : FramedBundle X' Tor3 SpinGaugeGroup}
  {q : Equation X} {q' : Equation X'}

/-- For a sequence of smooth solutions to the boundary conditions, tame
and with temporal guards bounded: smooth convergence after Dirichlet
gauges on a neighborhood of each compact set.

Applied with X the exterior and X' the cap, both compact; and also
with X the exterior's collar (for varying exterior).
-/
theorem compact_pair {I : Type} {U : Ultrafilter I}
    {z : I → Configuration X} {z' : I → Configuration X'}
    {L ρ : ℝ} {tx : Bool} {φ : TorusAngles} {θ : I → TorusAngles}
    (hR : Collar.CollarCompatible t B q)
    (hs : t.side = .neg) (hw : 1 / 8 < t.width) (hc : t.Covers)
    (hR' : Collar.CollarCompatible t' B' q')
    (hs' : t'.side = .pos) (hw' : 1 / 8 < t'.width) (hc' : t'.Covers)
    {K : Set TorusAngles} (hK : IsCompact K)
    (hz : ∀ᶠ i in U,
      CurvatureControlled q B.bundle (z i) L ∧ CurvatureControlled q' B'.bundle (z' i) L ∧
      θ i ∈ K ∧ ∃ h u v, BoundaryConditions tx φ (θ i) h u v ρ t B (z i) t' B' (z' i)) :
    DirichletCompactOn U q B.bundle z ∧ DirichletCompactOn U q' B'.bundle z' :=
  PairCompactness.compact_pair hR hs hw hc hR' hs' hw' hc' hK hz

end Yamabe.Localization.Seam.Patch

end

end OAI
