module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ReedFloor
public import OAI.NumberTheory.Langlands.AG.GD.Map.Bead
public import OAI.NumberTheory.Langlands.AG.Multi

/-!
# Palette beads and twist projection to the risen lug
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Set _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R} {l : ℕ}

namespace Lug
variable (Z : Lug S l) {r : Reed S} (k : l ≤ r.level)

def crest : (Z.twist r k).space ⟶ (Z.rise k).space :=
  pb.lift (Z.twistMap k) ((Z.twist r k).map ≫ r.base) (Z.twist_pullback k).w

lemma crest_pullback : IsPullback (Z.twist r k).map (Z.crest k) r.base (Z.rise k).map :=
  (.of_right (Z.twist_pullback k) rfl (Z.rise_pullback k) :
    IsPullback (Z.crest k) (Z.twist r k).map (Z.rise k).map r.base).flip

lemma crest_equivariant :
    (Z.twist r k).act.Equivariant (Z.rise k).act (Z.crest k) :=
  .of_two (Z.rise_pullback k) (Z.rise_equivariant k) (Z.rise k).equivariant
    (Z.twist_equivariant k) ((Z.twist r k).equivariant.trans r.e) le_rfl

def crestMap := (Z.crest_equivariant k).map

lemma crest_arr :
    (Z.twist r k).gdMap.arr ≫ r.e.map.arr = (Z.crestMap k).arr ≫ (Z.rise k).gdMap.arr :=
  rfl

end Lug

lemma Reed.repeat_arr {X : Space R.k} {f : X ⟶ S.atlas l} (P : (S.gd l).Action f) :
    (repeatMap P).arr ≫ P.map.arr = (ofAction P).e.map.arr := by
  ext A b
  exact Reframe.Arrow.ext rfl (Shape.Actor.lower_refl b.actor).symm

namespace Eon.Valid

variable {a : ℕ} {q : Eon} [ReelBase R]
  (h : q.Valid S a) (i : R.I) (α : Type) [Finite α]

def beacon : GD.Map (h.node i α).gd (S.gd q.l) (h.reed i α).base :=
  (h.reed i α).e.map

lemma beacon_cart : (h.beacon i α).Cart := (h.reed i α).e.reed_cart

variable [WrapAPI R.k]

lemma bead : (h.beacon i α).Bead (h.node i α).cap := by
  let P := palette.action (h.ppAct i) α
  exact ⟨_,_,P,_,_,Reed.repeatMap P,
    palette.shell (ReelBase.branch h i) _ _,inferInstance,inferInstance,rfl, Reed.repeat_arr P,
    by ext x; change ptMap (𝟙 (h.node i α).space) x ∈ (h.node i α).cap ↔ _; simp⟩

lemma twist_bead (Z : Lug S l) (k : l ≤ (h.reed i α).level) :
    (Z.crestMap k).Bead (Z.node h i k α).cap :=
  (h.bead i α).base (Z.crest_pullback k) (Z.rise k).gdMap (Z.twist _ k).gdMap
    (Z.crest_arr k) (Z.crest_equivariant k).reed_cart

end Eon.Valid
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
