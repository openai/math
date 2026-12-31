module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Arch

/-! # Actor tools for lifting roofs -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space _root_.CategoryTheory Shape

variable {R : Roster} {S : Shape R}

namespace Reframe

variable {X Y U : Space R.k} {G : GD U} {l : ℕ∞}
  {q : X ⟶ S.inputs} {r : Y ⟶ S.inputs}
  {P : Reframe l q} {f : U ⟶ X}

lemma map_fits (a : GD.Map G P.gd f) {A} (b : G.arr A) :
    (a.arr.app b).actor.Fits (q.app (f.app (G.src.app b))) := by
  rw [← a.src]
  exact (a.arr.app b).fits

lemma map_act_eq (a : GD.Map G P.gd f) {A} (b : G.arr A) :
    P.act _ _ (map_fits a b) = f.app (G.tgt.app b) :=
  (P.act_congr rfl (a.src b).symm).trans (a.tgt b)

lemma exists_map_actor
    (a : GD.Map G P.gd f) (Q : Reframe l r) (g : U ⟶ Y)
    (he : ∀ {A} (x : U A), r.app (g.app x) = q.app (f.app x))
    (hb : ∀ {A} (b : G.arr A) h,
      Q.act (a.arr.app b).actor (g.app (G.src.app b)) h = g.app (G.tgt.app b)) :
    ∃ m : GD.Map G Q.gd g, ∀ {A} (b : G.arr A),
      (m.arr.app b).actor = (a.arr.app b).actor := by
  exact ⟨{
    arr := {
      app b := ⟨g.app (G.src.app b), (a.arr.app b).actor, by rw [he]; exact map_fits a b⟩
      naturality d b := Arrow.ext ((G.src ≫ g).naturality ..)
        (congrArg (Arrow.actor (q := q)) (a.arr.naturality d b)) }
    src _ := rfl
    tgt b := hb b _
    comp x y e := Arrow.ext (congrArg g.app (G.src_comp x y e))
      (congrArg (Arrow.actor (q := q)) (a.comp x y e))
    }, fun _ => rfl⟩

end Reframe

namespace Model

variable {O : Layer S} {T : Trait S} {U : Space R.k} {M : Model O T}
  {src : U ⟶ M.space}

/-- Residual edge at parameter zero. -/
lemma Slack.edge {N : Precision S} {m} (s : M.Slack N m)
    {A B} (f : A ⟶ B) {u v : U A}
    {e : S.inputs A} {a : S.Actor O.level A} {h}
    (zero : R.line.map f (M.flexBase.app (src.app u)) = (0 : R.Coord B))
    (he : s.lift (src.app u) e a h = src.app v) :
    ∃ b : (M.gd.restrict src).arr B, b.left = U.map f u ∧ b.right = U.map f v ∧
      b.val.actor = Actor.map f a := by
  have eq := congrArg (M.space.map f) he
  rw [s.natural, s.specialize _ _ _ _ ((M.flexBase.naturality ..).trans zero)] at eq
  refine ⟨⟨_, _, ⟨M.space.map f (src.app u), Actor.map f a, ?_⟩,
    ⟨(src.naturality ..).symm, eq.trans (src.naturality ..).symm⟩⟩, rfl,rfl,rfl⟩
  have w := h.map f
  erw [Trait.map_nudge,zero,Trait.nudge_at_zero] at w
  rwa [M.input_eq, M.flexBase.naturality, zero, T.input_zero]

end Model
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
