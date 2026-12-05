module

public import OAI.Yamabe.Fredholm.ClosedEquations
import OAI.Yamabe.Index.GaugeIndex
import OAI.Yamabe.Index.TrilinearSymbol
import OAI.Yamabe.Dirac.SymbolClutching
import OAI.Yamabe.Index.RoundSymbol
import OAI.Yamabe.Gauge.DiracRepresentation
import OAI.Yamabe.Index.SymbolIntertwiners
import OAI.Yamabe.Dirac.CliffordIndex
import OAI.Yamabe.Index.EllipticSymbol
import OAI.Yamabe.Elliptic.AdjointDef
import OAI.Yamabe.Elliptic.SmoothKernel
import OAI.Yamabe.Sobolev.Domain
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import OAI.Yamabe.Index.SymbolInvariance
import OAI.Yamabe.Manifolds.Bundle.Tensors

namespace OAI

/-!
# The diagonal structure

Additional result: the diagonal combined structure has index zero, with
no sphericity assumption. Indeed, on this structure the matter symbol
is isomorphic to the adjoint ASD symbol.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8
open scoped Yamabe.NormedInstances

namespace Yamabe.Index

open Manifolds Monopole

venue X E4
variable [Boundaryless X] [CompactSpace X]
  {P : Bundle X SO4}

open Gauge Dirac

omit [MeasurableSpace X] [BorelSpace X] in
/-- Along the diagonal, isomorphic symbols have equal index. -/
private theorem ind_eq
    {E F G H : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    (r : SymbolData E F) (s : SymbolData G H)
    {θ : Solder X E4}
    (hB : (P.push SpinGaugeGroup.split).Regular ⊤)
    (hθ : (P.push SpinGaugeGroup.split).rotationBundle.SmoothSolder ⊤ θ)
    (a : E ≃L[ℝ] G) (b : F ≃L[ℝ] H)
    (sym : ∀ v x, s.σ v (a x) = b (r.σ v x))
    (src : ∀ g x, s.ρ (SpinGaugeGroup.split g) (a x) = a (r.ρ (SpinGaugeGroup.split g) x))
    (tgt : ∀ g y, s.τ (SpinGaugeGroup.split g) (b y) = b (r.τ (SpinGaugeGroup.split g) y)) :
    r.index (P.push SpinGaugeGroup.split) θ = s.index (P.push SpinGaugeGroup.split) θ :=
  (r.ellSym hB hθ).symbolIndex_iso (s.ellSym hB hθ)
    (f := fun _ => a) (g := fun _ => b)
    (fun _ => Bundle.smoothSectionWithin_intertwiner fun _ _ => (src _ _).symm)
    (fun _ => Bundle.smoothSectionWithin_intertwiner fun _ _ => (tgt _ _).symm)
    (fun _ => a.bijective) (fun _ => b.bijective)
    (fun _ _ => sym _)

omit [MeasurableSpace X] [BorelSpace X] in
/-- Diagonal twist has index zero. -/
public theorem index_twist {q : Equation X} (hP : P.Regular ⊤) (hq : q.RegularBackground P) :
    Fredholm.monopoleIndex q (P.push SpinGaugeGroup.split) = 0 := by
  let B := P.push SpinGaugeGroup.split
  have hB : B.Regular ⊤ := hP.push SpinGaugeGroup.split
  have rot : B.rotationBundle = P := by
    apply Bundle.ext
    funext x y
    exact SpinGaugeGroup.rot_split (P.frame x y)
  rw [← rot] at hq
  have hθ : B.rotationBundle.SmoothSolder ⊤ q.solderForm := fun _ => hq.solder _ (Set.mem_univ _)
  obtain ⟨a, b, sym, src, tgt⟩ := diagonal
  rw [index_bridge hB hq, fullSymbol, asdSymbol.index_prod spinorCliffordPair hB hθ,
    ind_eq spinorCliffordPair asdSymbol.flip hB hθ a b sym src tgt,
    asdSymbol.symbolIndex_flip hB hθ, add_neg_cancel]

end Yamabe.Index

end OAI
