module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Loom.LoomAPI
public import OAI.NumberTheory.Langlands.GradeSeq.Flow.Carries

/-!
# Heating a Loom input and transporting the whole output

Abstract step for Paper 7 Hermite transfer.
Grade from a broad to an end window; at intermediate widths transfer through
a Jensen `Flow`. `Step` collects assumptions for one auxiliary comparison,
using a given far parameter. `StepAPI` concludes a pairing inequality after
taking the far parameter arbitrarily large.

Note `Split` here is definitionally `CSplit` from ColumnFold (split mono).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Loom

variable {I : Type} {U : UFrame I} {w v : I → PosReal}

/-- Relation for wide-to-thin grading. -/
abbrev GradeRel (S : GradeSeq.{0,0} U) (D : WidthDiv U w v)
    (x : Unit → (S.win w).Flags) (y : (S.win v).Flags) : Prop :=
  S.Grades D (x ()) y

/-- Exact flow transport. -/
abbrev FlowRel {S : GradeSeq.{0,0} U} {B : Batch U} (F : S.Flow w v B)
    (x : B.Path → (S.win w).Flags) (y : (S.win v).Flags) : Prop :=
  F.Carries x y

/-- All horizontal readings orthogonal to a given vector (the vertical). -/
def Level {X : Type} [Dist X] [Zero X] {C : Canvas} (s : Loom C X) (V : X) : Prop :=
  ∀ p, IsIdempotentElem p → pairing V (s.book.pos p) = 0 ∧ pairing V (s.book.neg p) = 0

/-- Transport at one far/heat parameter. Labels overview:

* `x` broad tester, `y` final desired test vector, `A` parameter.
* Start at width `b`. Grade to `w`. Flow into `v`. Grade to `e`.
* `u,t` book data for matrix gates at flow sources/target.
  `moves` supplies primitives necessary to transport probes.
* `P,Q` input/output stencil (Hermite interpolator). Transferred.
* `T` filler; `c` desired column at input. Both gates internal
  but not necessarily transferred!
* `L` vertical scale (chosen to suit target Boils estimate).
* Source tester bounds for actual input probe, kernel of filler
  first-coordinate row, positive and negative auxIn.
-/
structure Step (C : Canvas) (S : GradeSeq.{0,0} U) {b e : I → PosReal}
    (x : (S.win b).Flags) (y : (S.win e).Flags) (A : ℝ) where
  w : I → PosReal
  v : I → PosReal
  D₁ : WidthDiv U b w
  D₂ : WidthDiv U w v
  D₃ : WidthDiv U v e
  huge₁ : D₁.Long
  huge₃ : D₃.Long
  B : Batch.{0,0} U
  F : S.Flow w v B
  u : B.Path → Loom C (S.win w).Flags
  t : Loom C (S.win v).Flags
  moves : Moves (FlowRel F) u t
  level_u (p) : Level (u p) (S.vertical w)
  level_t : Level t (S.vertical v)
  P : ∀ p, (u p).Stripe
  Q : t.Stripe
  stencil : FlowRel F (fun p => (u p).stencil (P p)) (t.stencil Q)
  T : ∀ p, (u p).Stripeˣ
  c : ∀ p, Matrix C.Tags Unit (u p).R
  split_c (p) : Split (c p)
  thread : (S.win w).Internal (fun p => (u p).thread (c p))
  filler : (S.win w).Internal (fun p => (u p).stencil (T p))
  L : ℝ
  nonneg : 0 ≤ L
  boils_u (p) :
    (u p).BoilsLeft A (dilate L (S.vertical w)) (P p) (T p) (c p)
  boils_t : t.BoilsRight A (dilate L (S.vertical v)) Q
  test_probe (p) : 0 ≤ S.test D₁ x ((u p).probe (c p))
  test_ker (p) : 0 ≤ S.test D₁ x ((u p).ker (T p))
  test_plus (p) : 0 ≤ S.test D₁ x ((u p).plus C.auxIn)
  test_minus (p) : 0 ≤ S.test D₁ x ((u p).minus C.auxIn)
  grades : S.Grades D₃ t.basic y

/-- Main Step and helper lemmas so users can work without the general relation calculus. -/
class StepAPI : Prop where
  test {I : Type} {U : UFrame I} [U.CI]
    (C : Canvas) (S : GradeSeq.{0,0} U)
    {b e : I → PosReal} (D : WidthDiv U b e)
    (x : (S.win b).Flags) (y : (S.win e).Flags) :
    (∀ A : ℝ, 1 ≤ A → Nonempty (Step C S x y A)) →
      0 ≤ S.test D x y
  grade {I : Type} {U : UFrame I} [U.CI] {C : Canvas} {S : GradeSeq.{0,0} U}
    {w v : I → PosReal} {D : WidthDiv U w v}
    {u : Unit → Loom C (S.win w).Flags} {t : Loom C (S.win v).Flags} :
    Moves (GradeRel S D) u t → Routes (GradeRel S D) u t
  flow {I : Type} {U : UFrame I} [U.CI] {C : Canvas} {S : GradeSeq.{0,0} U}
    {B : Batch U} {w v : I → PosReal} {F : S.Flow w v B}
    {u : B.Path → Loom C (S.win w).Flags} {t : Loom C (S.win v).Flags} :
    Moves (FlowRel F) u t → Routes (FlowRel F) u t

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Loom
