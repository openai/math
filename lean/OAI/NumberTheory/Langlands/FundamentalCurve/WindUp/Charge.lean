module

public import OAI.NumberTheory.Langlands.ED.VH.RenewalVH
public import OAI.NumberTheory.Langlands.ED.Closure
import OAI.NumberTheory.Langlands.ED.PencilClosure
import OAI.NumberTheory.Langlands.ED.VH.ClosureVH
import OAI.NumberTheory.Langlands.ED.Family
import OAI.NumberTheory.Langlands.ED.Upper.UpperPath
import OAI.NumberTheory.Langlands.ED.Width.WidthBlockBasic

/-! # Mixed degree -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WindUp

open CategoryTheory.Langlands

open ArithmeticIntersections ED
open scoped ED.Standard

/-- Rank and degree at a mixed width, including its existence on the box product. -/
public theorem charge
    {R : Arith} [R.Compatible] {s : Scalar R}
    {d e ι : Type} [Fintype d] [Fintype e] [Fintype ι]
    {D : Set (Width d)} {T : Diagram d R.B} {A : Diagram e R.B}
    (hs : s.Valid) (t : s.Vertical D T) (pos : 0 < brank (T 0)) (a : s.Horizontal A)
    (x : ι → d → GaussRat) (y : ι → e → GaussRat) :
    let X i := GaussRat.toComplex ∘ x i
    let Y i := GaussRat.toComplex ∘ y i
    let W := ∑ i, Width.offBlock (x i) (y i)
    let B := s.prod D Set.univ T A
    IsBox s.target (tensorBi _) D Set.univ T A B ∧ W ∈ joint D Set.univ ∧
    brank (B W) = brank (T 0) * brank (A 0) ∧
    bdeg (B W) = brank (T 0) * bdeg (A 0) - brank (A 0) * ∑ i, ∑ j,
      (vgram D T (X i) (X j) * star (gram A (Y i) (Y j)) +
        s.vomega D T (X i) (X j) * star (s.homega A (Y i) (Y j))).re := by
  let := pencilExtension.{0}
  let := VH.proof
  intro X Y W B
  have z : W.corner Sum.inl = 0 := by simp [W]
  have m : W.corner Sum.inl ∈ D := z.symm ▸ t.zero
  refine ⟨(t.family hs).isBox (a.family hs), t.upper.joint_right_univ.mpr m, ?_,
    VH.degree hs t a pos x y⟩
  simpa only [z] using VH.rank hs t a W m

end OAI.NumberTheory.Langlands.FundamentalCurve.WindUp
