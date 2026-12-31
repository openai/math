module

public import OAI.NumberTheory.Langlands.LatticeModifications.Twin
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Syntax

/-!
Stabilizer and orbit arms of twin centres.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space Wall


open _root_.CategoryTheory Shape
attribute [local instance_reducible] Roster.duo

variable {R : Roster} {A : R.Alg} (S : Shape R)

namespace Shape
def peel (c : Bool) (l : ℕ∞) : S.duo.atlas l ⟶ S.atlas l where
  app x i := x (c,i)
  naturality _ _ := rfl

def peelMap (c : Bool) (l : ℕ∞) :
    GD.Map (S.duo.gd l) (S.gd l) (S.peel c l) where
  arr := {
    app := fun a =>
      ⟨(S.peel c l).app a.src, fun i => a.actor (c,i), fun i => a.fits (c,i)⟩
    naturality := fun _ _ => rfl }
  src _ := rfl
  tgt _ := rfl
  comp _ _ _ := rfl
end Shape

variable {S}
namespace Badge

theorem peel_shade (b : Badge S R.home) (c : Bool) {l : ℕ}
    {p : (S.duo.atlas l).Pt} (h : p ∈ b.twin.shade l) :
    ptMap (S.peel c l) p ∈ b.shade l := by
  refine GD.mapsTo_hull (S.peelMap c l) ?_ h
  rintro _ rfl
  rw [Set.mem_singleton_iff, Axle.spot, ← bpt_comp, Category.assoc, ofPoint_comp]
  rfl

theorem mem_twin_stabilizer (b : Badge S A) (j : R.duo.JAll) :
    j ∈ b.twin.stabilizer ↔ ∀ c : Bool, (fun i => j (c,i)) ∈ b.stabilizer := by
  constructor
  · rintro ⟨a,h,e⟩ c
    refine ⟨(fun i => a (c,i)), fun i => h (c,i), Badge.ext ?_ ?_⟩
    · exact congrArg (fun b => (S.peel c _).app b.data) e
    · exact congrArg (fun b => fun i => b.g (c,i)) e
  · intro h
    choose a ha he using h
    refine ⟨(fun i => a i.1 i.2), fun i => ha i.1 i.2, Badge.ext ?_ ?_⟩
    · funext ⟨c,i⟩
      exact congrArg (fun b => b.data i) (he c)
    · funext ⟨c,i⟩
      exact congrArg (fun b => b.g i) (he c)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Badge
