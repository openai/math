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

namespace Crossing

variable {F : File R d} {A B : Team S d} (a : Crossing p F A) (b : Crossing p F B)

private lemma move :
    ∃ u, A.Natural B u ∧ ∀ (X) (x : vb X),
      (a.bridge x).Arrives (b.bridge x) (fun _ => aid _) (u X) := by
  classical
  let u (X) : Mor (A X) (B X) :=
    if x : vb X then (a.bridge x).morB (b.bridge x) (fun _ => aid _) else 0
  have m (X) (x : vb X) :
      (a.bridge x).Arrives (b.bridge x) (fun _ => aid _) (u X) := by
    unfold u
    rw [dite_eq_left x]
    exact (a.bridge x).arrives ..
  refine ⟨u,?_,m⟩
  intro X Y x y f
  exact ((a.arrives x y f).seq (m Y y)).unique
    (((m X x).seq (b.arrives x y f)).of_eq (fun i => by rw [Mor.seq_aid,Mor.aid_seq]))

include a b in
theorem isoOn : A.IsoOn B := by
  obtain ⟨u,p,m⟩ := a.move b
  obtain ⟨v,q,n⟩ := b.move a
  exact ⟨u,v,p,q,fun X x => ⟨
    ((m X x).seq (n X x)).unique ((a.bridge x).arrives_aid.of_eq (fun _ => Mor.aid_seq _)),
    ((n X x).seq (m X x)).unique ((b.bridge x).arrives_aid.of_eq (fun _ => Mor.aid_seq _))⟩⟩

end Crossing
end OAI.NumberTheory.Langlands.FundamentalCurve.Oasis
