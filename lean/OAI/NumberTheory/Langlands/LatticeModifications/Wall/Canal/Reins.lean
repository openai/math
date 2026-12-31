module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Channel

/-!
# Making a hoist via an equivariance condition
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space Shape
variable {R : Roster} {S S' : Shape R}
  {A : Space R.k} {G : GD A} {n : ℕ} {r : Reed S} {l : Reed S'} {D : Setting R}
  {C : Channel G r S' n} {dot : Bows S S'}
  {p : Scan D r} {q : Scan D l}

namespace Channel
variable (C) (le : (l.level : ℕ∞) ≤ n)

def Equivariant (f : A ⟶ l.Y) :=
  ∀ ⦃B⦄ (x : G.arr B), l.act.act (Actor.lower le (C.lower.arr.app x).actor)
    (f.app (G.src.app x)) ((C.lower.arr.app x).fits.lower le) = f.app (G.tgt.app x)

variable {C le}

def map {f : A ⟶ l.Y} (e : C.Equivariant le f) : GD.Map G l.act.gd f where
  arr := {
    app x := ⟨f.app (G.src.app x),_,(C.lower.arr.app x).fits.lower le⟩
    naturality g x := Reframe.Arrow.ext ((G.src ≫ f).naturality g x) (by
      rw [C.lower.arr.naturality]
      exact Actor.lower_map ..) }
  src _ := rfl
  tgt x := e x
  comp x y h := Reframe.Arrow.ext (congrArg f.app (G.src_comp x y h)) (by
    exact (congrArg (fun z => Actor.lower le z.actor) (C.lower.comp x y h)).trans (map_mul ..))

end Channel

lemma Hoist.equivariant (H : Hoist C dot p q) : C.Equivariant H.le H.f := by
  intro _ x
  exact (l.act.act_congr (H.actor x).symm (H.map.src x).symm).trans (H.map.tgt x)
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
