module

public import OAI.NumberTheory.Langlands.ProductRoom
public import OAI.NumberTheory.Langlands.CAT0Defs

/-!
# Mixed specialization arena

Package generic active, passive, tensor cuts and the three BT spaces
for local specialization. Used to reduce argument counts. Total units.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure


/-- The data of one specialization setting (typically evaluated).
Passive mass one. Includes displacement convolution. -/
structure Arena where
  A : Type
  B : Type
  C : Type
  X : Type
  Y : Type
  Z : Type
  [clA : CompleteLattice A]
  [rkA : Ranked A]
  [okA : CutOK A]
  [clB : CompleteLattice B]
  [rkB : Ranked B]
  [okB : CutOK B]
  [clC : CompleteLattice C]
  [rkC : Ranked C]
  [okC : CutOK C]
  [ltX : Lattice X]
  [rkX : Ranked X]
  [btX : BT X]
  [ccX : RankCC X]
  [meX : MetricSpace X]
  [csX : CompleteSpace X]
  [bmX : BTMetric X]
  [catX : CAT0 X]
  [zX : Zero X]
  [ltY : Lattice Y]
  [rkY : Ranked Y]
  [btY : BT Y]
  [ccY : RankCC Y]
  [meY : MetricSpace Y]
  [csY : CompleteSpace Y]
  [bmY : BTMetric Y]
  [catY : CAT0 Y]
  [zY : Zero Y]
  [ltZ : Lattice Z]
  [rkZ : Ranked Z]
  [btZ : BT Z]
  [ccZ : RankCC Z]
  [meZ : MetricSpace Z]
  [csZ : CompleteSpace Z]
  [bmZ : BTMetric Z]
  [catZ : CAT0 Z]
  [zZ : Zero Z]
  I : IndepPair A B C
  H : Prism A (0 : X)
  Q : Prism B (0 : Y)
  D : Prism C (0 : Z)
  P : BT.Product X Y Z
  compatible : P.Compatible I H Q D
  convolves : P.Convolves
  unit : rk (⊤ : B) = 1
  zeroX : rk (0 : X) = 0
  zeroY : rk (0 : Y) = 0
  zeroZ : rk (0 : Z) = 0

namespace Arena

attribute [instance] clA rkA okA clB rkB okB clC rkC okC
  ltX rkX btX ccX meX csX bmX catX zX
  ltY rkY btY ccY meY csY bmY catY zY
  ltZ rkZ btZ ccZ meZ csZ bmZ catZ zZ

variable (a : Arena)


lemma mass : BT.mass a.Y = 1 := a.Q.mass.trans a.unit

lemma origin : a.P.mul 0 0 = 0 := a.compatible.origin

abbrev act (w) := BTWin (0 : a.X) w

abbrev mix (w) := BTWin (0 : a.Z) w

lemma wall_rect (w : PosReal) (b : a.A) :
    a.P.wall a.origin (a.H.rect w b) = a.D.rect w (a.I.left b) :=
  BTWin.ext (a.compatible.left w b).symm

variable {Ω : Type*} [Preorder Ω] [MeasurableSpace Ω] {G : Grid Ω a.B}

abbrev room (hg : a.Q.Carries G) (w : PosReal) :
    RectReader Ω (a.act w) (a.mix w) :=
  a.P.room a.origin a.compatible.even hg w

abbrev single (S : Score a.B) (w : PosReal) :=
  a.room (a.Q.carries_linear S.grid) w

lemma reads (hg : a.Q.Carries G) {f : Ω → a.A} {c}
    (h : (a.I.reader G).Reads f c) (w : PosReal) :
    (a.room hg w).Reads (fun t => a.H.rect w (f t)) (a.D.rect w c) :=
  a.compatible.room_reads hg h w

lemma reads_single {S : Score a.B} {f : ℝ → a.A} {c}
    (h : (a.I.reader S.grid).Reads f c) (w : PosReal) :
    (a.single S w).Reads (fun t => a.H.rect w (f t)) (a.D.rect w c) :=
  a.reads _ h w

open MeasureTheory

lemma prob (G : Grid Ω a.B) : IsProbabilityMeasure G.law :=
  ⟨by rw [← ofReal_measureReal, G.total, a.unit, ENNReal.ofReal_one]⟩

lemma prob_room (hg : a.Q.Carries G) (w : PosReal) :
    IsProbabilityMeasure (a.room hg w).law := a.prob G

lemma law_single (S : Score a.B) (w : PosReal) :
    (a.single S w).law = S.law := rfl

lemma prob_score (S : Score a.B) : IsProbabilityMeasure S.law :=
  a.prob S.grid

end Arena

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure
