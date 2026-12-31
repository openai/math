module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Laws
public import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI
public import OAI.NumberTheory.Langlands.Transverse.BaseTailsAPI.BaseTails
public import OAI.NumberTheory.Langlands.WireTransverse
import OAI.NumberTheory.Langlands.TransverseWire

/-!
# Transverse properties of products and their extensions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}

open Transverse

variable [B.Valid] [T.ProductLaws]

theorem transverse (T : Tower B) [T.ProductLaws] (J : Type) [Finite J] [BaseStrongAPI] :
    UniversalTransverse (T.prod J).mass := by
  rw [show (T.prod J).mass = len B.R.N from funext (ProductLaws.mass _)]
  exact (BaseStrongAPI.strong B).universal

theorem tails (T : Tower B) [T.ProductLaws] (J : Type) [Finite J] [BaseTailsAPI] :
    Tails (T.prod J).mass := by
  rw [show (T.prod J).mass = len B.R.N from funext (ProductLaws.mass _)]
  exact BaseTailsAPI.tails B

variable {S : WireSys B.R.N} (f : (T.prod J).Emb S)
include f

theorem targets_transverse [BaseStrongAPI] [S.Independent] : S.HasTransverse :=
  (T.transverse J).hasTransverse S (funext f.mass_eq).symm

theorem targets_tails [BaseTailsAPI] : Tails S.mass :=
  funext f.mass_eq ▸ T.tails J

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
