module

public import OAI.Yamabe.PairedFillings.TorusBoundary
public import OAI.Yamabe.Manifolds.TorusCharts
public import OAI.Yamabe.TorusCap.DiskBundle.Coframe
public import OAI.Yamabe.TorusCap.Hexagonal.Frame
public import OAI.Yamabe.Localization.GeometricBounds

/-!
# Geometries for replacing a torus cap

The initial geometry varies along a path on the original filling. At surgery,
the old and new geometries agree on the exterior and induce the prescribed
cap and tube metrics. An isometric transport along the path determines the
coframe on the original cap.
-/

namespace OAI

@[expose] public noncomputable section

open Set Filter Topology

namespace Yamabe.Localization

open Manifolds Monopole
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8
open TorusCap

/-- Ordinary cap geometry. -/
def drumBase (p : Slope) : HybridGeometry DiskBundle :=
  HybridGeometry.ordinary (Solder.metric (DiskBundle.coframe p))

/-- Ordinary tube geometry. -/
def hexBase : HybridGeometry (ℝ × Tor3) :=
  HybridGeometry.ordinary (Solder.metric Hexagonal.frame)

/-- Geometries on the original filling and their isometric transport to surgery time. -/
structure InitialCapMatching (s : PairedFillings) where
  b₂ : ℝ → HybridGeometry (s.filling .old)
  good : HybridGeometry.RegularFamily (s.orientation .old) b₂
  right : (drumBase .old).Matches (b₂ 1) (s.glue .old).right
  tube : ∀ x ∈ (s.glue .old).tube.domain,
    hexBase.MatchesAt (b₂ 1) (s.glue .old).tube.embedding x
  capFrame : ℝ → Solder DiskBundle E4
  transFrame : ℝ → s.filling .old → E4 →L[ℝ] E4
  trans_iso : ∀ t x, IsGramIso ((b₂ t).g x) ((b₂ 1).g x) (transFrame t x)
  trans_smooth :
    (((tangentBundle (s.filling .old)).hom (tangentBundle (s.filling .old))).pull (@Prod.snd ℝ _)).SmoothSection ⊤
      (fun z => transFrame z.1 z.2)
  trans_one : ∀ x, transFrame 1 x = ContinuousLinearMap.id ℝ _
  cap_eq :
    let j := (s.glue .old).right
    ∀ t x, capFrame t x = DiskBundle.coframe .old x ∘L
      (diff j x).inverse ∘L transFrame t (j x) ∘L diff j x

/-- Matching of the exterior, cap and tube geometries through surgery. -/
structure TerminalCapMatching (s : PairedFillings) (b₂ : HybridGeometry (s.filling .old))
    (bE : HybridGeometry s.exterior) (bₙ : HybridGeometry (s.filling .new)) : Prop where
  exteriorData_regular : bE.Regular s.exteriorOrientation
  surgeryData_regular : bₙ.Regular (s.orientation .new)
  left₂ : bE.Matches b₂ (s.glue .old).left
  matchesNewExterior : bE.Matches bₙ (s.glue .new).left
  matchesNewCap : (drumBase (s.slope .new)).Matches bₙ (s.glue .new).right
  matchesNewTube : ∀ x ∈ (s.glue .new).tube.domain,
    hexBase.MatchesAt bₙ (s.glue .new).tube.embedding x

end Yamabe.Localization

end

end OAI
