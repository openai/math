module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Parameters
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Model
public import OAI.NumberTheory.Transcendence.MixedTate.Rankin.Defs
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Form

@[expose] public section

open scoped ComplexConjugate
open UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular

open Elliptic Rankin Analytic

def Params.IsBeta {O : Orbit} (p : Params O) (m : ℕ)
    (S : CurveModel p.M) (u : (ZMod p.M)ˣ) (η : Form (S.Y.pt Qc)) : Prop :=
  ∃ B : ℂ → ℂ, PolyBound B ∧
    ∀ z : ℂ, 0 < z.im →
      η.eval (S.u ∘ ofComplex) z =
        B z • Ext.ι (ContinuousLinearMap.id ℝ ℂ) +
          (contracted m u.val (u.val * p.a) z *
            conj (eis m (u.val * p.a) (u.val * (p.q : ZMod p.M)) z)) •
          Ext.ι Complex.conjCLE.toContinuousLinearMap

end OAI.NumberTheory.Transcendence.MixedTate.Modular
