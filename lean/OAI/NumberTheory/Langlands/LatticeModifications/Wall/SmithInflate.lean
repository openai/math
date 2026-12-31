module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Smith
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LiningAPI.Lining
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ArchActor

/-! # Lifting roofs to a new layer -/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space _root_.CategoryTheory Shape

variable {R : Roster} {S S' : Shape R} {O : Layer S} {O' : Layer S'}
  {T : Trait S} {T' : Trait S'} {U : Space R.k}
  {M : Model O T} {src : U ⟶ M.space}

private lemma special_point {A} {u : U A}
    (zero : M.flexBase.app (src.app u) = (0 : R.Coord A)) :
    ∃ x : M.port src A, x.val.2 = u :=
  ⟨⟨(⟨(src.app u,⟨_,zero⟩),rfl⟩,u),rfl⟩,rfl⟩

private lemma special_arrow {A} (a : (M.gd.restrict src).arr A)
    (zero : M.flexBase.app (src.app a.left) = (0 : R.Coord A)) :
    ∃ b : (M.foyer src).arr A, (M.embark src).arr.app b = a := by
  have hz : M.flexBase.app (src.app a.right) = (0 : R.Coord A) := by
    rw [← a.edge.tgt]
    rw [← a.edge.src] at zero
    change O.t.app (M.map.app (M.act.act _ _ a.val.fits)) = _
    rw [M.equivariant.act]
    exact (O.t_lift ..).trans zero
  obtain ⟨x,hx⟩ := special_point zero
  obtain ⟨y,hy⟩ := special_point hz
  have he : M.gd.Edge a.val (M.spIncl.app x.val.1) (M.spIncl.app y.val.1) := by
    rw [x.2,y.2,hx,hy]; exact a.edge
  obtain ⟨c, ⟨e,t⟩,-⟩ := M.foyer_ff he
  exact ⟨⟨x,y,c,e⟩,GD.Restrict.Arrow.ext hx hy t⟩

private lemma forget_lift (O : Layer S) {A} {x : O.space A}
    {p : (Layer.plain S O.level).space A} (e : O.forget.app x = p)
    {q q' : S.inputs A} (eq : q = q')
    {a : S.Actor O.level A} {ha hq ha' hq'} :
    O.forget.app (O.lift q a x ha hq) =
      (Layer.plain S O.level).lift q' a p ha' hq' := by
  subst p q'
  exact Prod.ext (O.t_lift ..) (O.base_lift ..)

namespace Arch

variable {P : Arch M (.plain S' O'.level) T' src} (g : P.Glaze O')

private lemma lift_obj [LiningAPI R] (v : O'.Valid) :
    ∃ G : U ⟶ O'.space,
      (∀ {A} (u : U A), O'.forget.app (G.app u) = P.tgt.app u) ∧
      ∀ {A} (x : M.port src A), G.app x.val.2 = (g.top.app x).val := by
  let i := pb.snd M.spIncl src
  refine (LiningAPI.lift v P.tgt i (g.top ≫ O'.spIncl) ?_ ?_ ?_).imp ?_
  · ext A x : 1
    exact Prod.ext ((g.top.app x).2.trans (P.top.app x).2.symm)
      (congrArg (fun f => f.app x) g.over)
  · intro A x y e
    exact Subtype.ext (Prod.ext (M.foyer_injective
      (x.2.trans ((congrArg src.app e).trans y.2.symm))) e)
  · exact fun u z => special_point ((P.base u).symm.trans z)
  · rintro G ⟨over,eq⟩; exact ⟨fun u => congrArg (fun f => f.app u) over,
      fun x => congrArg (fun f => f.app x) eq⟩

section
variable (G : U ⟶ O'.space)
  (over : ∀ {A} (u : U A), O'.forget.app (G.app u) = P.tgt.app u)
  (eq : ∀ {A} (x : M.port src A), G.app x.val.2 = (g.top.app x).val)
include eq

private lemma sp_act {A} (a : (M.gd.restrict src).arr A)
    (zero : M.flexBase.app (src.app a.left) = (0 : R.Coord A)) (h) :
    (O'.reframe T').act (P.map.arr.app a).actor (G.app a.left) h = G.app a.right := by
  obtain ⟨b,rfl⟩ := special_arrow a zero
  exact Eq.trans
    (show _ = (O'.spAct.act _ _ (Reframe.map_fits g.map b)).val from
      O'.lift_congr
        (show T'.input.app (O'.t.app (G.app b.left.val.2)) = 0 by
          rw [eq, (g.top.app b.left).2,T'.input_zero])
        ((g.actor b).trans (P.top_actor b)).symm (eq b.left))
    ((congrArg Subtype.val (Reframe.map_act_eq g.map b)).trans (eq b.right).symm)

include over

private lemma act [LiningAPI R] (v : O'.Valid) {A} (a : (M.gd.restrict src).arr A) (h) :
    (O'.reframe T').act (P.map.arr.app a).actor (G.app a.left) h = G.app a.right := by
  apply LiningAPI.ext v
  · rw [over]
    change _ = P.tgt.app ((M.gd.restrict src).tgt.app a)
    rw [← Reframe.map_act_eq P.map a]
    apply forget_lift _ (over a.left)
    exact congrArg (fun x => T'.input.app x.1) (over a.left)
    exact T'.allowed _
  intro K f _ z
  erw [Reframe.map_act]
  have zz : O'.t.app ((O'.reframe T').act _ _ h) = _ := (O'.t_lift ..).trans ((congrArg Prod.fst (over a.left)).trans (P.base _))
  have zz' : M.flexBase.app (src.app (U.map f a.left)) = (0 : R.Coord K) := by
    rwa [src.naturality,M.flexBase.naturality, ← zz]
  have e : (P.map.arr.app ((M.gd.restrict src).arr.map f a)).actor =
      Actor.map f (P.map.arr.app a).actor :=
    congrArg Reframe.Arrow.actor (P.map.arr.naturality f a)
  let b := (M.gd.restrict src).arr.map f a
  have fits := Reframe.map_fits P.map b
  have fits' : (P.map.arr.app b).actor.Fits (T'.input.app (O'.t.app (G.app b.left))) := by
    have h' : O'.t.app _ = _ := congrArg Prod.fst (over b.left)
    rw [h']; exact fits
  exact ((O'.reframe T').act_congr e.symm (G.naturality ..).symm).trans
    ((sp_act g G eq b zz' fits').trans (G.naturality ..))
end

private lemma tests [LiningAPI R] (v : O'.Valid)
    (Q : Arch M O' T' src) (over : ∀ {A} (u : U A), O'.forget.app (Q.tgt.app u) = P.tgt.app u)
    (actor : ∀ {A} (b : (M.gd.restrict src).arr A),
      (Q.map.arr.app b).actor = (P.map.arr.app b).actor)
    {J : Precision S} {J' : Precision S'} {m n : ℕ} {s : M.Slack J m}
    (h : P.Tests s J' n) : Q.Tests s J' n := by
  intro A B _ _ hB u w ne f hf z e a ha t
  obtain ⟨e',c,hc,ct,eq⟩ := h hB u w ne f hf z e a ha t
  have e1 : O'.t.app (Q.tgt.app u) = (Layer.plain S' O'.level).t.app (P.tgt.app u) :=
    congrArg Prod.fst (over u)
  refine ⟨e',c,by rwa [e1], ?_, fun b l r i => (actor b).trans (eq b l r i)⟩
  have : IsLocalRing B := by let := hB.toField; infer_instance
  apply LiningAPI.ext_local v _ f hf
  · obtain ⟨b,l,r,i⟩ := s.edge f z t
    have eq0 : S'.inputs.map f (T'.nudge J' n (O'.t.app (Q.tgt.app u)) e') =
        T'.input.app (O'.t.app (Q.tgt.app b.left)) := by
      erw [Trait.map_nudge,l,Q.tgt.naturality]; erw [O'.t.naturality f (Q.tgt.app u)]
      have h0 : O'.t.app _ = _ := Q.base u
      rw [h0,z,Trait.input_zero,Trait.nudge_at_zero]
    erw [O'.map_lift]
    have left : Q.tgt.app b.left = _ := (congrArg Q.tgt.app l).trans (Q.tgt.naturality ..)
    have right : Q.tgt.app b.right = _ := (congrArg Q.tgt.app r).trans (Q.tgt.naturality ..)
    erw [← right]
    change _ = Q.tgt.app ((M.gd.restrict src).tgt.app b)
    rw [← Reframe.map_act_eq Q.map b]
    exact O'.lift_congr eq0 ((actor b).trans (eq b l r i)).symm left.symm
  · rw [over, ←ct]
    apply forget_lift _ (over u)
    rw [e1]

public lemma inflate [LiningAPI R] (v : O'.Valid) :
    ∃ Q : Arch M O' T' src, Q.Realizes g ∧
      ∀ {J J'}, P.Holds J J' → Q.Holds J J' := by
  obtain ⟨G,over,eq⟩ := lift_obj g v
  obtain ⟨a,ha⟩ := Reframe.exists_map_actor P.map (O'.reframe T') G
    (fun u => congrArg (fun x => T'.input.app x.1) (over u)) (act g G over eq v)
  let Q : Arch M O' T' src := ⟨G,fun u => (congrArg Prod.fst (over u)).trans (P.base u),a,P.cover⟩
  have ht : Q.top = g.top := by
    ext A x : 1; exact Subtype.ext (eq x)
  refine ⟨Q, ⟨?_,ha,ht,?_⟩, fun h n => (h n).mono ?_⟩
  · ext A u : 1; exact over u
  · ext A b : 1
    apply Reframe.Arrow.ext
    · change O'.spAct.gd.src.app (Q.topMap.arr.app b) = O'.spAct.gd.src.app (g.map.arr.app b)
      rw [Q.topMap.src,g.map.src, ht]
    · rw [Q.top_actor,g.actor,P.top_actor]
      exact ha _
  · rintro m ⟨s, hs⟩
    exact ⟨s, tests v Q over ha hs⟩

end Arch
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
