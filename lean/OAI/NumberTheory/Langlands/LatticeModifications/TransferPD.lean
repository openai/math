module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedTransfer
public import OAI.NumberTheory.Langlands.LatticeModifications.PushPD
public import OAI.NumberTheory.Langlands.AG.GD.Action.Span

/-! # Marker PD transfer -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space uBranch

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
    {n : ℕ} {E : Type} [Finite E] {σ : E ≃ E} {u v w : List (Step n E)}
    {L : SlotLevel v} {H : SlotLevel w}
    {b : uAtlas p k σ w H.l ⟶ uAtlas p k σ v L.l}
    {F : GD.Map (uAtlas.action p k σ H.room).gd (uAtlas.action p k σ L.room).gd b}

def uBranch.Transfer.span (r : Transfer L H F) :
    (pieceRel p k σ L.range L.room).Span (pieceRel p k σ H.range H.room) F where
  J := r.source
  proj := project ..
  act := r.act
  hi := r.hi
  lo := r.lo
  hi_equivariant := r.hi_equivariant
  lo_equivariant := r.lo_equivariant

variable [ChowBM k] [Biv (Space k)] [Orientation k]
    [JetOrientation p k n E] [ChainOrientation p k n E] [MarkerOrientation p k n E]

structure uBranch.Transfer.Comparison (r : Transfer L H F) (c : ℚ) : Prop where
  valid : r.span.Valid
  op (x : Op (bounded p k σ v L.a).toPt) :
    r.span.op (bounded.pd L.t L.l x) = c • bounded.pd H.t H.l (x.post r.put rfl)


variable (p k n E) in
class TransferLaw : Prop where
  lower (σ : E ≃ E) {w : List (Step n E)} (L H : SlotLevel w) ea et el es :
    (lowerTransfer p k σ L H ea et el es).Comparison 1
  stamp {σ : E ≃ E} {w : List (Step n E)} {j : J p k n σ} (L H : SlotLevel w)
      (ea : j.Allows L.a H.a) et el es :
    (stampTransfer L H ea et el es).Comparison 1
  turn (σ : E ≃ E) {u v : List (Step n E)}
      (L : SlotLevel (v.map (Step.map σ) ++ u)) (H : SlotLevel (u ++ v)) ea et el es :
    (turnTransfer p k σ L H ea et el es).Comparison ((p : ℚ) ^ wordDim v)

namespace uBranch
variable [TransferLaw p k n E] (p k σ)
  {a t l s t' l' s' : ℕ} (r : MarkRange w a t l) (H : uAtlas.Room w l s)
  (r' : MarkRange w a t' l') (H' : uAtlas.Room w l' s')
  (et : (t' : ℕ∞) ≤ t) (el : (l' : ℕ∞) ≤ l) (es : (s' : ℕ∞) ≤ s)

abbrev lowerSpan : (pieceRel p k σ r' H').Span (pieceRel p k σ r H)
    (uAtlas.lowerGD p k σ H H' el es) :=
  (rel_lower r bounded.ι_mapsBounded H r' H' et el es).span

lemma lowerSpan_valid : (lowerSpan p k σ r H r' H' et el es).Valid :=
  (TransferLaw.lower (p := p) (k := k) σ ⟨_,_,_,_,r',H'⟩ ⟨_,_,_,_,r,H⟩
    (show a ≤ a from le_rfl) et el es).valid

lemma lowerSpan_op [MarkProper p k n E] (x : Op (bounded p k σ w a).toPt) :
    (lowerSpan p k σ r H r' H' et el es).op (bounded.pd t' l' x) = bounded.pd t l x := by
  refine ((TransferLaw.lower (p := p) (k := k) σ ⟨_,_,_,_,r',H'⟩ ⟨_,_,_,_,r,H⟩
    (show a ≤ a from le_rfl) et el es).op x).trans ?_
  rw [one_smul]
  exact congrArg (bounded.pd t l) (x.post_id bounded.proper.rep)

end OAI.NumberTheory.Langlands.LatticeModifications.uBranch
