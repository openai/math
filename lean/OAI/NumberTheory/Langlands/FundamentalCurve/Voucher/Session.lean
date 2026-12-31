module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Batch
public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.BoothCross
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Canopy.CanopySquare
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimNeutral

/-! # Building the renewed tape in passage -/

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

open Filter Topology
variable {I : Type} {U : UFrame I} {k : Kit l m} {B : Batch I k}
variable {T : Arith} {Q : PrimePlaces T} {a : Passage U (fun _ => R) T}

structure Session (B : Batch I k) (a : Passage U (fun _ => R) T) (Q : PrimePlaces T)
    extends B.Live U where
  window (p) : PlaceBridge a (fun _ => P.place p) (Q.place p)
  places : Q.ValidOn t.uses
  dst : Box L → ℝ → T.Bundle
  shell (A w) : Canopy a (B.wall A w) (dst A w)
  accepts {A C u w} (f : ∀ i, Mor (B.wall A u i).obj (B.wall C w i).obj) :
    ∃ g, (shell A u).Drops (shell C w) f g
  discount (A w) : (dst A w).deg ≤ (t.S A w).deg
  fair (A) {u w} : u ≤ w →
    (dst A w).deg - (dst A u).deg ≤ (t.S A w).deg - (t.S A u).deg

namespace Session

variable (s : Session B a Q)

def source (w : ℝ) : T.Bundle := a.lim (s.roll_ui w)

def road (w) : Bridge a (B.roll w) (s.source w) := a.bridge _

abbrev bare (w) : Canopy a (B.roll w) (s.source w) := (s.road w).bare

variable [GoodModelAPI]

def tape : Tape Q L where
  mult := 1
  T := s.source
  uses := t.uses
  «S» := s.dst
  ev A w := (s.road w).mor (s.shell A w).over
    (fun i => (B.q i).ev _ _ ≫ₐ (s.shell A w).pad i)
  radT p u w := (s.road u).mor (s.road w) (fun i => (B.q i).radT p _ _)
  res A C w := (s.accepts (A := A) (C := C) (u := w) (w := w)
    (fun i => (B.q i).res _ _ _)).choose
  radS p A u w := (s.accepts (A := A) (C := A) (u := u) (w := w)
    (fun i => (B.q i).rad p _ _ _)).choose
  cross p A C w x y := (s.shell A w).cross (s.shell C w) (s.window p) x y
    (fun i => (B.q i).cross p _ _ _ _ _)

lemma ev (A w) : (s.bare w).Drops (s.shell A w)
    (fun i => (B.q i).ev (B.b i + w) A.profile) (s.tape.ev A w) :=
  Canopy.from_bare ..

lemma radT (p u w) : (s.bare u).Drops (s.bare w)
    (fun i => (B.q i).radT p (B.b i + u) (B.b i + w)) (s.tape.radT p u w) :=
  Canopy.bare_drops ..

lemma res (A C w) : (s.shell A w).Drops (s.shell C w)
    (fun i => (B.q i).res (B.b i + w) A.profile C.profile) (s.tape.res A C w) :=
  (s.accepts _).choose_spec

lemma radS (p A u w) : (s.shell A u).Drops (s.shell A w)
    (fun i => (B.q i).rad p (B.b i + u) (B.b i + w) A.profile) (s.tape.radS p A u w) :=
  (s.accepts _).choose_spec

omit [GoodModelAPI] in
lemma wall_size (A w) : (s.dst A w).rank = A.mass :=
  tendsto_nhds_unique (s.shell A w).rank (s.wall_rank ..)

lemma tape_neutral (w) : (s.tape.T w).Neutral :=
  (s.road w).neutral (s.roll_neutral w)

lemma tape_size {w} (hw : 0 ≤ w) : (s.tape.T w).rank = w :=
  tendsto_nhds_unique (s.bare w).rank (s.roll_peak hw)

end Session
end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
