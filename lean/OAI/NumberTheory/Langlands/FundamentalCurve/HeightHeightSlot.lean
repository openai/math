module

public import OAI.NumberTheory.Langlands.WireSys.HorizontalHeight
public import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.Jet
public import OAI.NumberTheory.Langlands.SlotsSetup
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.LevelSample
public import OAI.NumberTheory.Langlands.Profile.Mean
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSeq

/-!
# Slot transform API

The height action of the jet functor (`fc:ht:slot`).

We allow the general sample setup (e.g. at full level), both completed
and noncompleted form categories, positive tape multipliers and an
arbitrary valid horizontal stage as target that supports this slot.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith ED WireSys
open scoped Ac

section

variable [Division] {G : Type} [Group G] [TopologicalSpace G]
  [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {R : Arith} [R.NeutralTensor]
  (D : R.wires.SubRightAct (TimeGroup G)) (U : R.wires.Sub)
  (c c' : Bool) (s : Scalar R)

local notation "H" => (D.sub.horiz c)
local notation "H'" => (U.horiz c')
local notation "s₀" => D.sub.scalar s c
local notation "s₁" => U.scalar s c'

/-- A functor implements the Hecke action of a profile, with the indicated
tape multiplier and slot degree. -/
structure SlotTransform (J : AddMap (H).R (H').R) (mult b : ℝ) (g : Profile G) : Prop where
  linear (a : K0) (X : (H).R.C) :
    J.c.map (tScalar (s₀ a) X) = tScalar (s₁ a) (J.c X)
  rank (X) : (H').R.rank (J.g X) = mult * g.mass * (H).R.rank X
  affine : J.Affine (mult * g.moment) b
  horizontal {d : Type} [Fintype d] {A : Diagram d (H).R.B} :
    (s₀).Horizontal A → 0 < g.mass → (s₁).Horizontal (A.post J.bundleAF)
  gram {d : Type} [Fintype d] {A : Diagram d (H).R.B} :
    (s₀).Horizontal A → 0 < g.mass → ∀ x y,
      (g.mass : ℂ) * gram (A.post J.bundleAF) x y =
        (g.moment : ℂ) * gram A x y
  vec {d : Type} [Fintype d] {A : Diagram d (H).R.B} :
    (s₀).Horizontal A → ∀ x,
      (g.mass : ℂ) • s.vec (A.post (J.seq (U.horiz c').realize.toAddMap).bundleAF) x =
        (show D.sub.height s c from
          g.mean (D.heightRep s c) (D.sub.hvec s c A x)).val
  hvec {d : Type} [Fintype d] {A : Diagram d (H).R.B} :
    (s₀).Horizontal A → ∀ x,
      (g.mass : ℂ) • (U.hvec s c' (A.post J.bundleAF) x).val =
        (show D.sub.height s c from
          g.mean (D.heightRep s c) (D.sub.hvec s c A x)).val

end

class HeightSlotAPI [Division] : Prop where
  transform
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      {R : Arith} [Ambient R]
      {P : PrimePlaces R} {L : ℝ} {t : Tape P L} {l : t.Label G} {m : Sample P G}
      (h : SlotSetup l m)
      {D : R.wires.SubRightAct (TimeGroup G)} (hd : m.D = D)
      {s : Scalar R} (hs : s.Valid)
      {c c' : Bool} (hf : c = true → R.FormComplete) (hle : c ≤ c')
      {U : R.wires.Sub} (ht : (U.stage c').Valid c')
      (w : ℝ) {g : Profile G} (hg : (U.stage c').SlotOK l 0 g) :
    SlotTransform D U c c' s
      ((D.sub.stage c).jet (U.stage c') l m w 0 g)
      t.mult (l.slots.slot w g).deg g

end OAI.NumberTheory.Langlands.FundamentalCurve
