module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Target.Read
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.ArrowLaws.Arrows
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Laws
public import OAI.Combinatorics.Langlands.GradeLimit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionRanked
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window

/-!
# Graded transmission laws

See L7.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open Combinatorics.Langlands

open ArithmeticIntersections Mixed
open scoped Ac

open Filter

variable {I : Type} {A : I → Base} {V : ∀ i, View (A i)} {B : Base}
  (U : UFrame I) (S : Source V) (Y : Target V B)

/-- A limiting cost upper bound (in final units). -/
def Ceiling (V : ∀ i, View (A i)) (w : ℝ) (x : ∀ i, (V i).Cut w) (r : ℝ) : Prop :=
  ∀ s : ℝ, r < s → ∀ᶠ i in U.f, (V i).cost w (x i) ≤ ↑s

/-- Successful graded transmission; also ask separately for window translation. -/
structure Transmission : Prop extends ArrowLaws U S Y where
  balanced : S.Balanced U
  tape : Y.t.Laws
  mult : Y.t.mult = 1

  dryGrade [∀ i, (A i).R.Coherent] {w} : 0 ≤ w →
    ∃ G : GradeLimit U S.n (fun i => (V i).Cut w) (fun i => (V i).c) (Y.Raw w),
      G.cut = Y.gut w ∧ G.stair = S.stair w
  wetGrade [∀ i, (A i).R.Complete] [B.R.Complete] {w} : 0 ≤ w → ∀ p a b,
    ∃ G : GradeLimit U S.n (fun i => (V i).Win w p a b) (fun i => (V i).c) (Y.Win w p a b),
      G.cut = Y.wet w p a b ∧ ∀ i j, G.stair i j = (V i).sp w p a b (S.stair w i j)

  visible {w x r} : 0 ≤ w → Ceiling U V w x r → (Y.span w).Visible (Y.gut w x)
  fee {w x z r} : 0 ≤ w → Y.DryRead w x z → Ceiling U V w x r → -(Y.t.T w).d z ≤ ↑r
  sweep {w x z r} : 0 ≤ w → Y.DryRead w x z → Ceiling U V w x r → ∀ p a b,
    rdist (Y.sp w p a b z) (Y.wet w p a b fun i => (V i).sp w p a b (x i)) ≤ 2 * r

  dryBox {w} : 0 ≤ w → ∀ D, Y.DryRead w (fun i => (V i).box w D) (Y.finalBox w D)
  wetBox {w} : 0 ≤ w → ∀ p a b D,
    Y.WetRead w p a b (fun i => (V i).sp w p a b ((V i).box w D))
      (Y.sp w p a b (Y.finalBox w D))

  dryFlat {w} (D : Box 0.54) : D.mass < w →
    Tendsto (fun i => ∑ j, ((V i).c * rk ((V i).box w D ⊓ S.stair w i j) - S.k i j * D.mass))
      U.f (nhds 0)
  wetFlat {w} (D : Box 0.54) : D.mass < w → ∀ p a b, Tendsto (fun i =>
    ∑ j, ((V i).c *
        rk ((V i).sp w p a b ((V i).box w D) ⊓ (V i).sp w p a b (S.stair w i j)) -
      S.k i j * (Arith.width a b * D.mass))) U.f (nhds 0)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
