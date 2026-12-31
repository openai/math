module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Have
public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TransferAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModesAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TinyTheory.TinySpec
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactHave
public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveMore
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.ArtinBound

import OAI.NumberTheory.Langlands.DArtin
import OAI.NumberTheory.Langlands.GaloisReciprocity.StageBudgetProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.SeatProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.Slab
import OAI.NumberTheory.Langlands.GaloisReciprocity.TinyProof

/-! Backdrop supply and stage energy laws, assembly from inputs. -/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open Analysis.Langlands

open ArithmeticIntersections FundamentalCurve

theorem haveScene_of [Arith.HaveTiltTrick] [HaveTapeTransfer]
    [ModesTheory.{0}] [TinyTheory.{0}] [WaveTheory.{0}]
    [HaveWave] [HaveMesh] [Energy.GeometryAPI] [HavePureJump]
    [HaveContact] [HaveRestoration]
    (artinBound : ∀ {B : Base} [B.Valid] (T : Tower B) [T.Valid], Wave.ArtinBound T.K) :
    HaveScene where
  stageBudget {_} _ {T} _ q :=
    letI := artinBound T
    stageBudget_of_artinBound q
  tiny := tiny_uniform
  genuine_of c := c.genuine_of_slabLaw c.slab
  good_artin T := LieQuotient.good_artin T.K
  artin_frob T := LieQuotient.artin_frob T.K

end OAI.NumberTheory.Langlands.GaloisReciprocity
