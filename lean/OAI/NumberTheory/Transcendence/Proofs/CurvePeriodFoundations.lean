module

public import OAI.NumberTheory.Transcendence.Curves.ComparisonSpec
public import OAI.NumberTheory.Transcendence.Curves.Continuation.Spec
public import OAI.NumberTheory.Transcendence.Curves.Cover.RET
public import OAI.NumberTheory.Transcendence.Curves.Integrals.Piecewise
public import OAI.NumberTheory.Transcendence.Curves.Localization.CarrierSpec
public import OAI.NumberTheory.Transcendence.Curves.Localization.Defs
public import OAI.NumberTheory.Transcendence.Curves.Paths.BasisSpec
public import OAI.NumberTheory.Transcendence.Curves.Paths.GalRel
public import OAI.NumberTheory.Transcendence.Curves.Paths.Sheets
public import OAI.NumberTheory.Transcendence.Curves.RCost.DetCost
public import OAI.NumberTheory.Transcendence.Curves.Scheme.ComponentSpec
public import OAI.NumberTheory.Transcendence.Curves.ShrinkSpec
public import OAI.NumberTheory.Transcendence.Curves.Taylor.SpectralKit
public import OAI.NumberTheory.Transcendence.Curves.Taylor.Transfer
public import OAI.NumberTheory.Transcendence.Curves.Taylor.WindowKit
import OAI.NumberTheory.Transcendence.Curves.Connectivity
import OAI.NumberTheory.Transcendence.Curves.Continuation.Conclusion
import OAI.NumberTheory.Transcendence.Curves.Cover.Descent
import OAI.NumberTheory.Transcendence.Curves.Cover.Existence
import OAI.NumberTheory.Transcendence.Curves.Cover.Perfect
import OAI.NumberTheory.Transcendence.Curves.Localization.Carrier
import OAI.NumberTheory.Transcendence.Curves.Localization.Packet
import OAI.NumberTheory.Transcendence.Curves.Localization.Trace
import OAI.NumberTheory.Transcendence.Curves.Paths.Affine
import OAI.NumberTheory.Transcendence.Curves.Paths.Cuts
import OAI.NumberTheory.Transcendence.Curves.Paths.Riemann
import OAI.NumberTheory.Transcendence.Curves.Paths.SheetBounds
import OAI.NumberTheory.Transcendence.Curves.Perfect
import OAI.NumberTheory.Transcendence.Curves.RCost.Height
import OAI.NumberTheory.Transcendence.Curves.Taylor.SpectralProof
import OAI.NumberTheory.Transcendence.Curves.Taylor.TransferProof
import OAI.NumberTheory.Transcendence.Curves.Taylor.WindowProof

/-! # Curve Period Foundations -/

public section

theorem OAI.NumberTheory.Transcendence.Curves.FreeLine.assembled :
    OAI.NumberTheory.Transcendence.Curves.FreeLine :=
  @OAI.NumberTheory.Transcendence.Curves.Bipartite.assemblyStepFreeLine

theorem OAI.NumberTheory.Transcendence.Curves.Kernel.SeparatorClaim.assembled.{«u»} :
    OAI.NumberTheory.Transcendence.Curves.Kernel.SeparatorClaim.{«u»} :=
  @OAI.NumberTheory.Transcendence.Curves.Kernel.SeparatorClaim.assemblyStep.{«u»}

theorem OAI.NumberTheory.Transcendence.Curves.Cover.RET.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.RET :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.RET.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.FreeLine.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Kernel.SeparatorClaim.assembled.{0})

theorem OAI.NumberTheory.Transcendence.Curves.CurveCoord.assembled :
    OAI.NumberTheory.Transcendence.Curves.CurveCoord :=
  @OAI.NumberTheory.Transcendence.Curves.CurveCoord.assemblyStep

theorem OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled :
    OAI.NumberTheory.Transcendence.Curves.CurveTopo :=
  @OAI.NumberTheory.Transcendence.Curves.CurveTopo.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveCoord.assembled)

theorem OAI.NumberTheory.Transcendence.Curves.Kernel.CarrierClaim.assembled :
    OAI.NumberTheory.Transcendence.Curves.Kernel.CarrierClaim :=
  @OAI.NumberTheory.Transcendence.Curves.Kernel.CarrierClaim.assemblyStep

theorem OAI.NumberTheory.Transcendence.Curves.Cover.SpectralKit.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.SpectralKit :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.SpectralKit.assemblyStep

theorem OAI.NumberTheory.Transcendence.Curves.Kernel.KernelClaim.assembled :
    OAI.NumberTheory.Transcendence.Curves.Kernel.KernelClaim :=
  @OAI.NumberTheory.Transcendence.Curves.Kernel.KernelClaim.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Kernel.CarrierClaim.assembled)

theorem OAI.NumberTheory.Transcendence.Curves.Cover.Clopen.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.Clopen :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.Clopen.assemblyStep

theorem OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Cover.SpectralKit.assembled)

theorem OAI.NumberTheory.Transcendence.Curves.RCost.DetCost.assembled :
    OAI.NumberTheory.Transcendence.Curves.RCost.DetCost :=
  @OAI.NumberTheory.Transcendence.Curves.RCost.Short.assemblyStepHeight
    (@OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assembled)

theorem OAI.NumberTheory.Transcendence.Curves.FreeCover.assembled :
    OAI.NumberTheory.Transcendence.Curves.FreeCover :=
  @OAI.NumberTheory.Transcendence.Curves.FreeCover.assemblyStep

theorem OAI.NumberTheory.Transcendence.Curves.PerfectCover.assembled :
    OAI.NumberTheory.Transcendence.Curves.PerfectCover :=
  @OAI.NumberTheory.Transcendence.Curves.PerfectCover.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.FreeCover.assembled)

theorem OAI.NumberTheory.Transcendence.Curves.Perfect.assembled :
    OAI.NumberTheory.Transcendence.Curves.Perfect :=
  @OAI.NumberTheory.Transcendence.Curves.Perfect.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.PerfectCover.assembled)

theorem OAI.NumberTheory.Transcendence.Curves.CurveComponents.assembled :
    OAI.NumberTheory.Transcendence.Curves.CurveComponents :=
  @OAI.NumberTheory.Transcendence.Curves.CurveComponents.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Cover.Clopen.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)

theorem OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled :
    OAI.NumberTheory.Transcendence.Curves.ProGalois :=
  @OAI.NumberTheory.Transcendence.Curves.ProGalois.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Cover.RET.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CurveComponents.assembled)

theorem OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheets.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheets :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheets.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveComponents.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled)

theorem OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQuant.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQuant :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQuant.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.RCost.DetCost.assembled)

theorem OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQual.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQual :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQual.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQuant.assembled)

theorem OAI.NumberTheory.Transcendence.Curves.Continuation.ContinuationClaim.assembled :
    OAI.NumberTheory.Transcendence.Curves.Continuation.ContinuationClaim :=
  @OAI.NumberTheory.Transcendence.Curves.Continuation.ContinuationClaim.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Kernel.KernelClaim.assembled)
