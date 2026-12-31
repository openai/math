module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Batch
public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.BoothCross
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Win

/-! # Actual renewed tape in passage -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Voucher

open ArithmeticIntersections Arith Jet
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.Ambient]
variable {l : t.Label G} {m : PrimeMotion P G}
local notation "S" => m.D.sub.stage false
local notation "J" => m.atSlot false l

variable {I : Type} {U : UFrame I} {k : Kit l m} {B : Batch I k}
variable {T : Arith} {Q : PrimePlaces T} {a : Passage U (fun _ => R) T}
variable [GoodModelAPI]

/-- A new tape read from a live batch. -/
structure Scene (B : Batch I k) (a : Passage U (fun _ => R) T) (Q : PrimePlaces T)
    extends B.Live U where
  window (p) : PlaceBridge a (fun _ => P.place p) (Q.place p)
  tape : Tape Q L
  valid : tape.Valid
  full : tape.Full
  mult : tape.mult = 1
  uses : tape.uses = t.uses
  paper (w) : Bridge a (B.roll w) (tape.T w)
  wall (A w) : Bridge a (B.wall A w) (tape.S A w)
  ev (A w) :
    (paper w).mor (wall A w) (fun i => (B.q i).ev _ _) = tape.ev A w
  res (A C w) :
    (wall A w).mor (wall C w) (fun i => (B.q i).res _ _ _) = tape.res A C w
  rad (p A u w) :
    (wall A u).mor (wall A w) (fun i => (B.q i).rad p _ _ _) = tape.radS p A u w
  radT (p u w) :
    (paper u).mor (paper w) (fun i => (B.q i).radT p _ _) = tape.radT p u w
  cross (p A C w x y) :
    (window p).mor (wall A w) (wall C w) (fun i => (B.q i).cross _ _ _ _ _ _) =
      tape.cross p A C w x y

/-- Preliminary renewal: coherent full tape, before labels. -/
class SceneAPI : Prop where
  exists_scene
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [IsCompactLie G]
    {L : ℝ}
    {R : Arith} {P : PrimePlaces R} {t : Tape P L}
    [R.Ambient]
    {l : t.Label G} {m : PrimeMotion P G}
    {I : Type} {U : UFrame I} {k : Kit l m} {B : Batch I k}
    {T : Arith} {Q : PrimePlaces T} {a : Passage U (fun _ => R) T}
    [GoodModelAPI] [Ambient T] (h : B.Live U)
    (e : ∀ p, PlaceBridge a (fun _ => P.place p) (Q.place p))
    (vq : Q.ValidOn t.uses) :
    Nonempty (Scene B a Q)

end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
