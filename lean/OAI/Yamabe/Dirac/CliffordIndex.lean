module

public import OAI.Yamabe.Monopole.SpinGaugeLie
public import OAI.Yamabe.Monopole.SpinAxes
public import OAI.Yamabe.Dirac.CliffordIndexDef
public import OAI.Yamabe.Manifolds.Bundle.Combined
public import OAI.Yamabe.Dirac.DirectSumDef
public import OAI.Yamabe.Manifolds.Solder.FrameConnection
public import OAI.Yamabe.Elliptic.SmoothKernel
import OAI.Yamabe.Manifolds.Bundle.Tensors
import OAI.Yamabe.Manifolds.Bundle.ConnectionExistence
import OAI.Yamabe.Dirac.Fredholm
import OAI.Yamabe.Dirac.FirstOrder
import OAI.Yamabe.Dirac.LeviCivita
import OAI.Yamabe.Monopole.SpinFull
import OAI.Yamabe.Index.EllipticSymbol
import OAI.Yamabe.Elliptic.AdjointDef
import OAI.Yamabe.Sobolev.Domain
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import OAI.Yamabe.Index.SymbolInvariance

namespace OAI

set_option autoImplicit false
set_option maxSynthPendingDepth 8
open scoped Yamabe.NormedInstances

public section
namespace Yamabe

open Manifolds Monopole Index

variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

venue X (Rn 4)
variable [CompactSpace X] [Boundaryless X]

namespace Dirac.CliffordPair
open Elliptic

variable (r : SymbolData E F)
variable {B : Bundle X SpinGaugeGroup} {θ : Solder X (Rn 4)}

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] [FiniteDimensional ℝ F] in
theorem ellSym
    (hB : B.Regular ⊤) (hθ : B.rotationBundle.SmoothSolder ⊤ θ) :
    EllipticSymbol (B.push r.ρ) (B.push r.τ) (r.principalSymbol θ) := by
  obtain ⟨A, hA⟩ := hB.exists_conn
  have hh : θ.Regular (B.push SpinGaugeGroup.rotRep) ⊤ := hθ
  exact ⟨hB.push r.ρ, hB.push r.τ, ⟨_, r.sym.firstOrder hB hh hA⟩, r.principalSymbol_bij hh⟩

omit [MeasurableSpace X] [BorelSpace X] in
/-- Compute the index using smooth kernels of Dirac and its adjoint. -/
theorem index_kernel {A : Connection X SpinGaugeGroup}
    (hB : B.Regular ⊤) (hθ : B.rotationBundle.SmoothSolder ⊤ θ)
    (hA : B.SmoothConnection ⊤ A) (hlc : Connection.push SpinGaugeGroup.rot A = θ.leviCivita B.rotationBundle) :
    r.index B θ =
      (Module.finrank ℝ (smoothKernel (B.push r.ρ) (r.operator θ B A)) : ℤ) -
      Module.finrank ℝ (smoothKernel (B.push r.τ) (r.flip.operator θ B A)) := by
  have hh : θ.Regular (B.push SpinGaugeGroup.rotRep) ⊤ := hθ
  have lc : LeviCivitaCompatible SpinGaugeGroup.rotRep θ B A :=
    leviCivitaCompatible_of_push SO4.full SpinGaugeGroup.rot hB hθ hlc
  exact (r.ellSym hB hθ).symbolIndex_eq_finrank (r.adj.adjoint hB hh hA lc)

omit [MeasurableSpace X] [BorelSpace X] in
theorem symbolIndex_flip
    (hB : B.Regular ⊤) (hθ : B.rotationBundle.SmoothSolder ⊤ θ) :
    r.flip.index B θ = -(r.index B θ) := by
  obtain ⟨A, hA⟩ := hB.exists_conn
  have hh : θ.Regular (B.push SpinGaugeGroup.rotRep) ⊤ := hθ
  have hp := (r.ellSym hB hθ).symbolIndex_eq_index (r.sym.firstOrder hB hh hA) 16
  have hn := (r.flip.ellSym hB hθ).symbolIndex_eq_index (r.flip.sym.firstOrder hB hh hA) 16
  rw [index, index, hp, hn]
  exact r.index_flip 16 hB hh hA

omit [MeasurableSpace X] [BorelSpace X] in
theorem index_eq_of_iso {C : Bundle X SpinGaugeGroup} {u : X → SpinGaugeGroup}
    (hB : B.Regular ⊤) (hC : C.Regular ⊤) (hθ : B.rotationBundle.SmoothSolder ⊤ θ) (hθ' : C.rotationBundle.SmoothSolder ⊤ θ)
    (hu : B.SmoothBundleMap C ⊤ u) (hurot : ∀ x, SpinGaugeGroup.rot (u x) = 1) :
    r.index B θ = r.index C θ := by
  apply (r.ellSym hB hθ).symbolIndex_iso (r.ellSym hC hθ')
    (hu.push r.ρ).smoothSection (hu.push r.τ).smoothSection
    (fun x => (r.ρ (u x)).bijective)
    (fun x => (r.τ (u x)).bijective)
  intro x ξ v
  have he (e : Rn 4) :
      r.σ e (r.ρ (u x) v) = r.τ (u x) (r.σ e v) := by
    have hrot : SpinGaugeGroup.rotRep (u x) = 1 := by
      change SO4.gl (SpinGaugeGroup.rot (u x)) = 1
      rw [hurot, map_one]
    rw [← r.sym.equiv, hrot]
    rfl
  exact he _

omit [MeasurableSpace X] [BorelSpace X] in
theorem index_prod (r' : SymbolData G H)
    (hB : B.Regular ⊤) (hθ : B.rotationBundle.SmoothSolder ⊤ θ) :
    (r.prod r').index B θ = r.index B θ + r'.index B θ :=
  (r.ellSym hB hθ).symbolIndex_prod (r'.ellSym hB hθ)

end Dirac.CliffordPair
end Yamabe

end
end OAI
