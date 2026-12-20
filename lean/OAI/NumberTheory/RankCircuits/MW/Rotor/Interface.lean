/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.MW.Rotor.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW.Rotor

open NSA Growth HX HX.Obj Square Cabinet
open scoped Square.CastFees Stage.Bounds Rotor.Hints

set_option synthInstance.maxSize 4096
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [PlaceAPI] [SQ.Passage]
  {C : Cabinet} {S : Stage C.z} (R : Rotor C S)

variable (x : C.Loop)

/-- Competitor placement. The heights we use are `Stage.height`, not raw
`invoice` prices. `P` is the actual paid flag; `u` stands for a change
of coordinates common across atoms. -/
structure Places (c : ℝˢ) (u : C.Line) (z : Ink) (F P : S.V.Flag) : Prop where
  mark : R.Mark z
  box : F.box c
  paid : P.box c
  ready : R.Ready x P
  near : P.d₁ ((C.play S.s (C.lamp x z)).move ((C.play S.s u).move F)) / S.V.dim ≺ₐ[R.B] 1

variable {I : Type} [Fintype I]
  (z : I → Ink) (w r : I → C.G.R) (t : I → I → C.G.R) (m n : C.G.R)

/-- Pricing parameters in BG. One may take `r,t` to be literally
`R.charge` or only through `B`. Centering and sums also through `B`. -/
structure Table : Prop where
  weight (i) : 0 ≤ w i ∧ w i ≼ₐ[R.B] 1
  single (i) : r i =ₐ[R.B] R.charge (z i)
  pair (i j) : t i j =ₐ[R.B] R.charge (z i - z j)
  mass : m =ₐ[R.B] ∑ i, w i
  bid : n =ₐ[R.B] ∑ i, w i * r i
  unit : 1 ≼ₐ[R.B] n
  center (i) : ∑ j, w j * t i j =ₐ[R.B] m * r i + n


variable (c : ℝˢ) (u : C.Line) (F P : I → S.V.Flag)

/-- The conclusion of BG. Energy test needn't be predetermined,
just *some* Blue test. The output flag X is good both for BG and
for prox, the latter useful for energy-height interplay. -/
structure Receipt (X : S.V.Flag) (e : Test C.E) : Prop where
  box : X.box c
  blue : Blue e
  main :
    m * S.height ((C.play S.s u).move X) + n * R.energy x e X +
        (∑ i, w i * (m * r i + n) * sqDist X (F i) / 2) -
        (∑ i, ∑ j, w i * w j * t i j * sqDist (F i) (F j) / 4)
      ≤ₐ[R.B] ∑ i, w i * S.height (P i)
  prox (Y : S.V.Flag) : Y.box c →
      S.height ((C.play S.s u).move X) + (∑ i, w i * r i * sqDist X (F i) / 2)
    ≤ₐ[R.B] S.height ((C.play S.s u).move Y) + (∑ i, w i * r i * sqDist Y (F i) / 2)

/-- Flag BG target. -/
def BG : Prop :=
  ∀ {I : Type} [Fintype I] (x : C.Loop) {u : C.Line} {c z} {w r : I → C.G.R} {t m n F P},
    C.Works u → R.Cap c →
    R.Table z w r t m n →
    (∀ i, R.Places x c u (z i) (F i) (P i)) →
    ∃ X e, R.Receipt x w r t m n c u F P X e


variable (S) in
/-- Observer allowed in spectator conclusions: commutes with axis
operators reading brightly within a positive postage budget. -/
def Observer (d : S.V.End) : Prop :=
  ∀ (f : Card C.E) {t}, 0 ≤ t → S.r.Mod (t / S.N) →
    C.Bright (C.draw x f) →
    C.Sign (post C.E t) (C.draw x f) →
    Commute d (C.listen S.s (C.draw x f))

structure Moved (z : Ink) (F P : S.V.Flag) : Prop where
  box : P.box c
  near : P.d₁ ((C.play S.s (C.lamp x z)).move F) / S.V.dim ≺ₐ[R.B] 1
  ready : R.Ready x P

structure Deal (z : Ink) (F P N : S.V.Flag) : Prop where
  plus : R.Moved x c z F P
  minus : R.Moved x c (-z) F N
  main : S.height P + S.height N ≤ₐ[R.B]
    2 * (S.height F + R.charge z * R.pulse x false F)
  leak (d) : Observer S x d →
    P.leak d P + N.leak d N ≤ 2 * F.leak d F

/-- One-axis Koszul target. -/
def Brokers : Prop :=
  ∀ (x : C.Loop) {c z F}, R.Cap c → R.Mark z →
    (F : S.V.Flag).box c → R.Ready x F →
    ∃ P N, R.Deal x c z F P N
