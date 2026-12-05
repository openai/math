module

public import OAI.Yamabe.PairedFillings.TorusBoundary
public import OAI.Yamabe.Manifolds.TorusCharts
public import OAI.Yamabe.TorusCap.DiskBundle.Coframe
public import OAI.Yamabe.TorusCap.Hexagonal.Frame
public import OAI.Yamabe.Localization.GeometricBounds

namespace OAI

/-!
# Compatible base geometries for cap replacement

The closed old-slope path (`InitialCapMatching`) and its extension across
cap replacement (`TerminalCapMatching`). To coordinate equation data through the
path with the cap trivialization (`capFrame`), we record an explicit
metric transport (`transFrame`) as well.
-/

set_option autoImplicit false
@[expose] public noncomputable section

open Set Filter Topology

namespace Yamabe.Localization

open Manifolds Monopole
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8
open TorusCap

def drumBase (p : Slope) : HybridGeometry DiskBundle :=
  HybridGeometry.ordinary (Solder.metric (DiskBundle.coframe p))

def hexBase : HybridGeometry (ℝ × Tor3) :=
  HybridGeometry.ordinary (Solder.metric Hexagonal.frame)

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
  cap_eq : let j := (s.glue .old).right
           ∀ t x, capFrame t x = DiskBundle.coframe .old x ∘L
             (diff j x).inverse ∘L transFrame t (j x) ∘L diff j x

structure TerminalCapMatching (s : PairedFillings) (b₂ : HybridGeometry (s.filling .old))
    (bE : HybridGeometry s.exterior) (b₃ : HybridGeometry (s.filling .new)) : Prop where
  exteriorData_regular : bE.Regular s.exteriorOrientation
  surgeryData_regular : b₃.Regular (s.orientation .new)
  left₂ : bE.Matches b₂ (s.glue .old).left
  left₃ : bE.Matches b₃ (s.glue .new).left
  right₃ : (drumBase .new).Matches b₃ (s.glue .new).right
  tube₃ : ∀ x ∈ (s.glue .new).tube.domain,
    hexBase.MatchesAt b₃ (s.glue .new).tube.embedding x

end Yamabe.Localization

end

end OAI
