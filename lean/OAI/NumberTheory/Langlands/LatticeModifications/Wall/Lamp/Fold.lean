module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.Inflate
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.Enamel

/-!
# Anchor pullback suffices for inflation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Lamp
open _root_.CategoryTheory AG Space

lemma Together.restrict {k : Type} [CommRing k] {X Y Z : Space k}
    {G : GD X} {H : GD Y} {m : Z ⟶ Y}
    {f g} {a : GD.Map G (H.restrict m) f} {b : GD.Map G (H.restrict m) g}
    (e : f = g)
    (h : Together (a.trans (H.restrictMap m)) (b.trans (H.restrictMap m))) :
    Together a b := by
  refine ⟨e,?_⟩
  subst g
  ext A z : 2
  apply GD.Restrict.Arrow.ext
  · exact a.src _ |>.trans (b.src _).symm
  · exact a.tgt _ |>.trans (b.tgt _).symm
  exact congrArg (fun f => f.app z) h.arr

open _root_.CategoryTheory AG Space Ordnance Mint Portico Filter
variable {R : Roster} [ReelBase R] {S S' : Shape R}
  {A : Ordnance S} {B : Ordnance S'}
  {O : Layer S}
  {M : Model O A.T} {U : Space R.k} {src : U ⟶ M.space}
  {τ : Type} {E : A.Edition τ}
  {a b : ℕ} {q r : Eon} {h : q.Valid S' a} {h' : r.Valid S b}
  {i : R.I} {α β : Type} [Finite α] [Finite β]
  {N : Node R.k} {z : Street E (h'.reed i β) N}
  {P : Arch M (.plain S' q.l) B.T src} {c : N.Roof (h.node i α)}

def Folds (P : Arch M (.plain S' q.l) B.T src)
    {w} (K : GD.Map N.gd M.special.gd w)
    (c : N.Roof (h.node i α)) : Prop :=
  ∃ l, ∃ m : GD.Map c.domain.gd (M.foyer src) l,
    IsPullback c.src l w (M.gate src) ∧
    Together (c.forget.map.trans K) (m.trans P.roof.forget) ∧
    Together (c.leg.map.trans (h.reed i α).e.map)
      ((m.trans P.topMap).trans (Layer.equivariant_spBase _).map)

omit [Finite β] in
lemma Folds.feet [SmithAPI R] {w} {K : GD.Map N.gd M.special.gd w}
    (fold : Folds P K c)
    (hold : P.Holds A.N B.N) (valid : M.Valid)
    {j : z.cells}
    (m : (z.val j).M.Map M)
    (unit : m.layer.e = 1)
    (eqv : (z.val j).M.act.Equivariant M.act m.map)
    (sq : Together ((z.win j).map.trans K) m.special.gdMap)
    (stay : ∀ k (a : (z.val j).Arrow (z.val k)), a.layer = .refl _ →
      Together (a.transplant.map.trans (z.win j).map) (z.win k).map)
    (Y : B.Cell (h.layer i α)) : ∀ᶠ k in z.soon, Foot z P c k Y := by
  obtain ⟨l,n,pb,close,far⟩ := fold
  let t := shiftPB _ P.cover m unit eqv
  let Q := P.preArch t
  let near := Q.roof.forget.trans (z.win j).map
  have g : Together (near.trans K) (t.spMap.trans P.roof.forget) :=
    (sq.pre Q.roof.forget).trans t.gate_together.symm
  obtain ⟨f,b,e⟩ := pb.exists_lift _ _ g.obj
  let u := near.lift f b
  have hi : Together (u.trans c.forget.map) near := ⟨b,rfl⟩
  have back : Together (u.trans n) t.spMap :=
    Together.restrict e ((close.pre u).symm.trans ((hi.post K).trans g))
  have top : Together (t.spMap.trans P.topMap) Q.topMap :=
    Together.symm ⟨P.pre_top t,P.pre_topMap t⟩
  obtain ⟨glaze,lo⟩ := glazes (h.reed i α) Q (u.trans c.leg.map)
    ((far.pre u).trans (((back.post P.topMap).trans top).post
      (Layer.equivariant_spBase _).map))
  exact Lamp.feet hold valid glaze u hi lo stay Y

end Lamp
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
