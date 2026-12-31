module

public import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Dice
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Map
public import OAI.NumberTheory.Langlands.WallPolicy

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Wall.Counter
open AG

variable {R : Roster} {S : Shape R} {σ : Type} [Finite σ]
  {P Q : Counter S σ}

lemma Healthy.sharp (p : P.Healthy) : P.desk.Sharp where
  cancel := by
    intro a b c e
    exact add_left_cancel (G:=P.E) e
  symm h := Disjoint.symm h
  apart {a b c} := by
    change Disjoint _ (P.costs.supp (b+c)) ↔ _
    rw [P.costs.supp_add p.good.toRegular, Set.disjoint_union_right]
    rfl

namespace Map.Good
variable {f : Map P Q}

lemma depth_scalar (g : f.Good) (q : Q.Healthy)
    (h : f.fee (VDivR.scalar _) = VDivR.scalar _) :
    (g.deskHom q).depth P.desk.top = Q.desk.top := by
  apply q.full.eCost_inj
  change Q.costs.eCost (g.depth q P.costs.scalar) = Q.costs.eCost Q.costs.scalar
  rw [g.eCost_depth, Costs.eCost_scalar, Costs.eCost_scalar, h]


lemma strip_split (g : f.Good) (q : Q.Healthy) (s : Q.M.Sees)
    {s' : P.M.Transplant Q.M} (e : f.fee = s'.fee) {a b : P.desk.E}
    (h : s'.Parts (P.costs.eCost a) (P.costs.eCost b)) :
    ∃ c d e, (g.deskHom q).depth a = c+d ∧
      (g.deskHom q).depth b = c+e ∧ Q.desk.apart d e := by
  obtain ⟨x,y,z,hx,hy,hz,a',b',k⟩ := h
  obtain ⟨c,rfl⟩ := q.full.range_eCost hx
  obtain ⟨d,rfl⟩ := q.full.range_eCost hy
  obtain ⟨e',rfl⟩ := q.full.range_eCost hz
  refine ⟨c,d,e', ?_, ?_, ?_⟩
  · change g.depth q a = c+d
    apply q.full.eCost_inj
    rw [g.eCost_depth,map_add,e,a']
  · change g.depth q b = c+e'
    apply q.full.eCost_inj
    rw [g.eCost_depth,map_add,e,b']
  · apply Set.disjoint_left.mpr
    rintro p u v
    obtain ⟨w,rfl⟩ := s hy u
    exact Set.disjoint_left.mp k (show w ∈ Q.M.supp _ from u) v

end Map.Good
end Wall.Counter
end OAI.NumberTheory.Langlands.LatticeModifications
