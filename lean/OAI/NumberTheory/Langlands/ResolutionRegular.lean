module

public import OAI.NumberTheory.Langlands.WireSys.Sub.Horizontal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Strong

/-!
# Regular resolutions

The regularity criterion is an equality of tilted suprema on wires plus
completeness, density. Then a valid resolution inherits coherence, and
realization is strong.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Arith
open scoped NNReal

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {X : C}

namespace WireSys.ArithModel

/-- Transform in the wire system. -/
def tiltSup (M : S.ArithModel) (J : List (ℝ≥0 × S.pred X)) (x : ℝ) : EReal :=
  ⨆ U : S.pred X, M.d U + ((J.map (fun p => (p.1 : ℝ) * rk (p.2 ⊓ U))).sum : ℝ) -
    (x * rk U : ℝ)

/-- The wire system sees the ambient tilted suprema. -/
def Optimized (M : S.ArithModel) : Prop :=
  ∀ ⦃X⦄ (J : List (ℝ≥0 × S.pred X)) (x : ℝ),
    (M.bundle X).tiltSup (J.map fun p => (p.1, M.cut p.2)) x = M.tiltSup J x

/-- Regularity criterion. -/
structure Regular (M : S.ArithModel) : Prop where
  coherent : M.R.Coherent
  complete : S.Complete
  dense (X : C) : Dense {p : S.pred X | M.d p ≠ ⊥}
  optimized : M.Optimized

end WireSys.ArithModel

namespace WireSys.Sub

variable {R : Arith} [R.NeutralTensor]

abbrev Regular (U : R.wires.Sub) : Prop :=
  U.arithModel.Regular

abbrev Optimized (U : R.wires.Sub) : Prop :=
  U.arithModel.Optimized

end WireSys.Sub

namespace WireSys.ArithModel.Resolution

/-- Extra properties in a regular resolution. -/
structure Good {M : S.ArithModel} (H : M.Resolution) (close : Bool) : Prop
    extends H.Valid close where
  coherent : H.R.Coherent
  trimmed : H.R.Trimmed
  dense : H.R.IsDense
  strong : H.realize.Strong

end WireSys.ArithModel.Resolution

namespace ArithmeticIntersections.Arith

/-- Regularity theorem. -/
class RegularResolutionAPI : Prop where
  good {C : Ac.{0}} [Tensor C] {S : WireSys C} {M : S.ArithModel}
      {H : M.Resolution} {close : Bool} :
    M.Regular → H.Valid close → H.Good close

end ArithmeticIntersections.Arith

variable [RegularResolutionAPI]

theorem WireSys.ArithModel.Regular.good {M : S.ArithModel}
    (h : M.Regular) {H : M.Resolution} {close : Bool} (v : H.Valid close) :
    H.Good close :=
  RegularResolutionAPI.good h v

theorem WireSys.Sub.Regular.horiz_good {R : Arith} [R.NeutralTensor]
    {U : R.wires.Sub} (h : U.Regular) (close : Bool) [ResolutionAPI close]
    (hc : close = true → R.FormComplete) :
    (U.horiz close).Good close :=
  RegularResolutionAPI.good h (U.horiz_valid close hc)

end OAI.NumberTheory.Langlands
