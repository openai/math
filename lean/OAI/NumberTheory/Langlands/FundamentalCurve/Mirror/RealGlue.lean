module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Glue
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.VarReal
public import OAI.CategoryTheory.Langlands.BiexactTensor
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.JoinAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Shuttle.Ready
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Shuttle.ShuttleFinish
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Shuttle.ShuttleCore

/-!
Gluing under RealAX, using JoinTheory.
Closure seam in assembly.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open CategoryTheory.Langlands

open Var
open scoped Ac

open Entangle
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable [Measured C] [LengthComplete C] [Abel N] [Measured N] [TensorExact C]

theorem glues [JoinTheory.{0}] {S : Stage M N C} (L : S.Laws)
    (ax : S.RealAX L) : Glues S := by
  intro _ _ _ _ _ _ _ _ hr R hR i q
  obtain ⟨H,h⟩ := Shuttle.ready L ax hr i
  exact ⟨_,h.glued hr hR (JoinTheory.join (h.pairing hr hR L)) q⟩
