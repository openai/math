module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HeightFacts.Signal
import OAI.NumberTheory.Langlands.Similarity

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.HeightFacts

open scoped Ac InnerProductSpace
open AG ED ArithmeticIntersections
open Division Section Section.Geo

variable [Curve] [OriginData] [LineData] [Division] [Realize]
variable [ClearNight]
attribute [local instance] ClearNight.panes
variable {R : Arith} {s : Scalar R}
variable {d e : Type} [Fintype d] [Fintype e]

open Arith

variable {S : Arith} {t : Scalar S}

theorem lines_post (F : Assignment d R.B) (q : AF R.B S.B) :
    lines (F.post q) = (lines F).post q := rfl

omit [OriginData] [LineData] [Division] [Realize]
lemma elliptic_post {F : Assignment d R.B} (f : Elliptic s.target F) (q : AF R.B S.B)
    (h : s.target.Preserves t.target q) :
    Elliptic t.target (F.post q) where
  short hi := h.exact (f.short hi)
  linear a X hx := by
    change q.map (F.map _) = _
    rw [f.linear a hx]
    exact h.linear a (F X)

/-- E.g. slot jets for positive mass. -/
theorem BundleFamily.dilate {F : Assignment d R.B} (f : BundleFamily s F)
    (q : AddMap R S)
    (h : ∀ (a : K0) (X : R.C),
      q.c.map (tScalar (s a) X) = tScalar (t a) (q.c X))
    {k : ℝ} (hk : 0 < k) (hr : ∀ X, S.rank (q.g X) = k * R.rank X) :
    BundleFamily t (F.post q.bundleAF) where
  toElliptic := elliptic_post f.toElliptic q.bundleAF
    { linear := fun a X => h a (R.obj X)
      exact := by
        intro _ _ _ i p hi
        exact @q.exactC _ _ _ (R.obj.map i) (R.obj.map p) hi }
  pos := show 0 < S.rank (q.g (R.gen (F _))) from
    (hr _).symm ▸ mul_pos hk f.pos

variable [R.NeutralTensor] {U V : R.wires.Sub} {c c' : Bool}

/-- Translation or refinement. -/
theorem BundleFamily.move {F : Assign U c d} (f : BundleFamily (U.scalar s c) F)
    (q : BasedTMap (U.horiz c).F (V.horiz c').F)
    (hr : ∀ X, (V.horiz c').R.rank (q.g X) = (U.horiz c).R.rank X) :
    BundleFamily (V.scalar s c') (F.post q.bundleAF) where
  toElliptic := elliptic_post f.toElliptic _ (q.target_preserves (fun _ => q.mapUnit_base _))
  pos := show 0 < (V.horiz c').R.rank (q.g ((U.horiz c).R.gen (F _))) from
    (hr _).symm ▸ f.pos

end OAI.NumberTheory.Langlands.FundamentalCurve.HeightFacts
