module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Oasis.Fountain
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UITail

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Oasis

open Filter AG ED ArithmeticIntersections Arith HeightFacts
open Division Section Section.Geo
open scoped Ac Topology

variable [Curve] [OriginData] [LineData] [Division] [Realize] [ClearNight]
attribute [local instance] ClearNight.panes

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
  {s : ∀ i, Scalar (R i)} {p : Passage U R S}
  {d e : Type} [Fintype d] [Fintype e]


omit [Curve] [OriginData] [LineData] [Division] [Realize] [ClearNight] [Fintype d] [Fintype e] in
private lemma diag_sum (x : d ⊕ e → ℚ) :
    Width.diag x = (Width.diag (x ∘ Sum.inl)).sum (Width.diag (x ∘ Sum.inr)) := by
  classical
  ext (_|_) (_|_) <;> simp [Width.diag,Width.sum,Matrix.diagonal_apply]

lemma pools [∀ i, (R i).Coherent] (p : Passage U R S)
    {F : File R d} {G : File R e} {H : File R (d ⊕ e)}
    (f : Ready U s F) (g : Ready U s G)
    (u : ∀ i, BundleProduct (s i) (F i) (G i) (H i)) : Ready U s H where
  elliptic i := (u i).toElliptic
  diag x := by
    rw [diag_sum]
    refine (p.closed.tensor (f.diag (x ∘ Sum.inl)) (g.diag (x ∘ Sum.inr))).of_iso
      (Eventually.of_forall fun i => ⟨?_⟩)
    let a := (u i).natural.some
    let D : Width d := Width.diag (fun j => x (.inl j))
    let E : Width e := Width.diag (fun j => x (.inr j))
    exact (R i).obj.iso ((skyNoon d e).sheen a D E).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Oasis
