module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HeightFacts
public import OAI.NumberTheory.Langlands.ED.Horizontal
import OAI.NumberTheory.Langlands.WireSys.Sub.Intrinsic

/-!
# Iris
The height q on rows is a nonnegative Hermitian form.
-/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.HeightFacts

open ArithmeticIntersections Arith ED
open scoped ComplexConjugate ComplexOrder

variable [Division] {R : Arith} {s : Scalar R} {d : Type} [Fintype d]

local notation "j" => GaussRat.toComplex

/-- fc:div:gram, on widths. -/
structure Iris (A : Diagram d R.B) : Prop where
  rank (W) : brank (A W) = brank (A 0)
  pos (W) : 0 < brank (A W)
  affine : ∃ L : Matrix d d ℂ →ₗ[ℂ] ℂ,
    ∀ W : Width d, (bdeg (A W) : ℂ) = bdeg (A 0) + L W.mat
  diag (x) : gram A (j ∘ x) (j ∘ x) = q A x
  add (x y z) : gram A (x + y) z = gram A x z + gram A y z
  scale (x y) (c : ℂ) : gram A (c • x) y = c * gram A x y
  herm (x y) : conj (gram A x y) = gram A y x
  psd (x) : 0 ≤ gram A x x
  nonneg (x) : 0 ≤ q A x

variable [PencilExtension.{0}]

private theorem ofMap {S : Arith} [S.Coherent] {t : Scalar S} {J : TFun R.B S.B}
    (m : s.Similarity t J 1)
    {A : Diagram d R.B} (f : s.Horizontal A) : Iris A := by
  have v := m.src
  have g := m.horiz f
  have p (x) : 0 ≤ gram A x x := by
    simpa only [m.gram_post f, Complex.ofReal_one, one_mul] using g.gram_nonneg m.tgt x
  refine
    { rank := f.rank v
      pos := f.pos_every v
      affine := ?_
      diag := f.gram_diag v
      add := f.gram_add_left v
      scale := f.gram_smul_left v
      herm := f.conj_gram v
      psd := p
      nonneg := ?_ }
  · have h := g.family m.tgt
    refine ⟨h.isDegree.poly.diff 0, fun W => ?_⟩
    simpa only [Diagram.post_obj, m.degree, one_mul] using
      (h.isDegree.eval (Set.mem_univ W)).symm.trans (h.degree_affine _)
  · intro x
    have h := p (j ∘ x)
    rw [f.gram_diag v] at h
    exact_mod_cast h

variable [R.NeutralTensor] {U : R.wires.Sub} {c : Bool}

theorem iris [R.Coherent] (v : s.Valid)
    {A : Diag U c d} (f : Family (U.scalar s c) A) : Iris A :=
  ofMap (U.realize_similarity v c) f

end OAI.NumberTheory.Langlands.FundamentalCurve.HeightFacts
