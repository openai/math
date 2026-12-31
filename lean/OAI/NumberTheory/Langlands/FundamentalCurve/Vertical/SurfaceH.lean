module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Surface
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.ScreenCohom
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Pencil
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Dark

/-!
# Statement of vertical cohomology and pencil
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {J : Type} [Finite J] {y : J} {L : T.Level}

/-- K* at a loss pattern, intersection of the kernels. -/
def star (A : T.Atlas) [A.Valid] {w} (hw : 0 ≤ w) (p : Pattern T y) :
    (T.prod J).pred (A.wire hw) :=
  letI := Fintype.ofFinite {i // i ≠ y}
  Finset.univ.inf (fun i : {i // i ≠ y} => A.kernel i.val hw (p.loss i))

variable [Serre.Available.{0}]

/-- All cohomology properties of `fc:axes:cohomology` and `fc:axes:pencil`
for a negative vertical category.

As in `Cohom.PencilCertificate`, using saturated graded modules.
`atoms`: line H⁰ formula, moreover with coefficients in any base
neutral X: sections of X(−P) read on the width tape tensored with X.

`horizontal`: natural comparisons for horizontal motions with lift,
radix and PF compatibilities; in particular on H⁰ in positive widths,
identified on horizontal objects (`Comparison.lift`). Thus pinning
compatibility guarantees coherence on H⁰, hence also H¹ via Čech.
-/
structure Scene.Claims (S : Scene y L .loss) {A : T.Atlas} [A.Valid]
    (c : A.Cohom S.seat) : Prop where
  correct : S.Correct c
  pencil : c.PencilCertificate
  atoms {w} (hw : 0 < w) (p) (X) :
    S.see (S.seat.cut (c.wireCutLeft hw ((S.bundle X).dark (S.line p)))) =
      (T.prod J).ten.cyl X (star A hw.le p.pat)
  horizontal (u : J → T.Z) (_ : u y = 1) {f : BasedTMap S.F S.F}
      (hf : S.Tracks S le_rfl le_rfl (.motion u) f) (e : Seat.Change S.seat S.seat f) :
    S.Matches S.toScreen c c e

/-- The fixed (unit) simultaneous marking gives such cohomology. -/
def SurfaceHTheorem (T : Tower B) : Prop :=
  ∀ (A : T.Atlas) [A.Valid] [A.Unit] (D : Family T), D.Good →
    ∀ {J : Type} [Finite J] (y : J) (L : T.Level),
      ∃ c : A.Cohom (D.cat y L .loss).seat, (D.cat y L .loss).Claims c

/-- Simultaneous choice with comparisons also for adding axes and raising levels. -/
def Simultaneous (T : Tower B) : Prop :=
  ∀ (A : T.Atlas) [A.Valid] [A.Unit] (D : Family T), D.Good →
    ∃ c : ∀ {J : Type} [Finite J] (y : J) (L : T.Level), A.Cohom (D.cat y L .loss).seat,
      (∀ {J : Type} [Finite J] (y : J) (L : T.Level), (D.cat y L .loss).Claims (c y L)) ∧
      (∀ {I J : Type} [Finite I] [Finite J] {x : I} {y : J} {L M : T.Level}
        (le : L ≤ M) (m : Move T x y), m.shift x = 1 → ∀ {f},
        (D.cat x L .loss).Tracks (D.cat y M .loss) le le_rfl m f →
        ∀ e : Seat.Change (D.cat x L .loss).seat (D.cat y M .loss).seat f,
          (D.cat x L .loss).Matches (D.cat y M .loss).toScreen (c x L) (c y M) e)

end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
