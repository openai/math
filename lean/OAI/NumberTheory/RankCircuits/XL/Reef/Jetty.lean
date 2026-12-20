module
public import OAI.NumberTheory.RankCircuits.XL.Reef.Ledge
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Generic
public import OAI.NumberTheory.RankCircuits.XL.Classic.Signal

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open Analytic Gal

class Jetty : Prop where
  signal {E : WeierstrassCurve ℚ} [E.IsElliptic]
    (P : Pt (spread E Xcyc)) (hP : Transcendental ℚ P.x)
    {p : Nat.Primes} (hp : 2 < p.val) (W : GRep p)
    (hr : Realizes E W) (hi : W.Irred) :
    Classic.Signal p W.trFr
