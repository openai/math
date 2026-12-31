module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Oasis.Fountain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.ArrivesOps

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


omit [OriginData] [LineData] [Division] [Realize]

lemma streams {F : File R d} (p : Passage U R S)
    (h : ∀ X, vb X → UI U (fun i => F i X)) :
    ∃ A, Nonempty (Crossing p F A) := by
  classical
  have exists_bundle (X : Sky d) :
      ∃ B : S.B, Nonempty (vb X → Bridge p (fun i => F i X) B) := by
    by_cases hx : vb X
    · exact ⟨_,⟨fun _ => p.bridge (h X hx)⟩⟩
    exact ⟨0,⟨fun h' => (hx h').elim⟩⟩
  choose B wb using exists_bundle
  let b (X) := (wb X).some
  let m {X Y} (f : Mor X Y) : Mor (B X) (B Y) :=
    if h : vb X ∧ vb Y then
      (b _ h.1).morB (b _ h.2) (fun i => (F i).map f)
    else 0
  have a {X Y} (x : vb X) (y : vb Y) (f : Mor X Y) :
      (b _ x).Arrives (b _ y) (fun i => (F i).map f) (m f) := by
    rw [show m f = _ from dite_eq_left (And.intro x y)]
    exact (b _ x).arrives ..
  let A : Team S d := {
    obj := B
    map := m
    id x := (a x x _).unique ((b _ x).arrives_aid.of_eq (fun i => (F i).id x))
    seq x y z f g := (a x z _).unique
      (((a x y f).seq (a y z g)).of_eq (fun i => (F i).seq x y z f g))
    add x y f g := (a x y _).unique
      (((a x y f).add (a x y g)).of_eq (fun i => (F i).add x y f g))
  }
  exact ⟨A,⟨⟨fun x => b _ x,a⟩⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Oasis
