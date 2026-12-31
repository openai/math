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


open Division.Laws

variable [Laws] [FiberLaw] [GeometryLaw]
    [∀ i, (R i).Coherent]

lemma Ready.ui {F : File R d} (h : Ready U s F) (X : Sky d) :
    vb X → UI U (fun i => F i X) := by
  let J := deck (d := d) hasEmbeddings
  suffices J.Pos (integerDiag d) X → UI U (fun i => F i X) from
    fun hx => this (Deck.integer_all hx)
  intro k
  induction k with
  | line hw =>
    obtain ⟨x,rfl⟩ := hw
    exact h.diag x
  | @retract X Y y f g c ih =>
    have hy : vb Y := y.vb
    have hx : vb X := (Deck.Pos.retract y f g c).vb
    apply ih.sandwich ih (Eventually.of_forall _)
    intro i
    let a := (R i).obj.map ((F i).map f)
    let b := (R i).obj.map ((F i).map g)
    have m : a ≫ₐ b = aid _ := by
      unfold a b
      rw [← AF.map_seq, ← (F i).seq hx hy hx,c,(F i).id hx,AF.map_aid]
    have iso : (a ≫ₐ b).IsIso := m.symm ▸ Mor.IsIso.aid _
    exact ⟨b,a,(R i).exact.map_epic (Mor.Epic.of_seq iso.epic),Mor.Monic.of_seq iso.monic⟩
  | extension x z t j k =>
    apply j.extension k (Eventually.of_forall _)
    intro i
    exact ⟨_,_,(h.elliptic i).short (bshort x.vb z.vb t)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Oasis
