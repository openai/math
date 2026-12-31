module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Vote
public import OAI.NumberTheory.Langlands.AG.GD.FF
public import OAI.NumberTheory.Langlands.AG.EQCDescent
public import OAI.NumberTheory.Langlands.AG.PicEquivalence
public import OAI.NumberTheory.Langlands.RelativeLocal

/-!
# Passing to atlases
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG _root_.CategoryTheory GhostSystem.Lat
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {X Y : Space k} {G : GD X} {H : GD Y} {s : GhostSystem p G n}
  {L M N : s.Lat} {I : Type}
  {Z : I → Space k} {J : ∀ i, GD (Z i)} {f : ∀ i, Z i ⟶ X}

open Space

lemma atlas_bij {g : Y ⟶ X} (h : FpqcSurj g) :
    Function.Bijective (EPic.pull (G.restrictMap g)) := by
  have := (GD.ff_restrict G g).pull_isEquivalence h
  exact EPic.pull_bijective _

variable [PerfectLocal p X] [PerfectLocal p Y]

lemma restrict_perfect (G : GD X) [PerfectLocal p G.arr] (g : Y ⟶ X) :
    PerfectLocal p (G.restrict g).arr := by
  let a := prod.lift G.src G.tgt
  let b : Y ×ₛ Y ⟶ X ×ₛ X := prod.lift (prod.fst ≫ g) (prod.snd ≫ g)
  let i : pb a b ⟶ (G.restrict g).arr := {
    app t := ⟨t.val.2.1,t.val.2.2,t.val.1,
      ⟨congrArg Prod.fst t.property,congrArg Prod.snd t.property⟩⟩
    naturality _ _ := rfl
  }
  let j : (G.restrict g).arr ⟶ pb a b := {
    app t := ⟨(t.val,t.left,t.right),Prod.ext t.edge.src t.edge.tgt⟩
    naturality _ _ := rfl
  }
  exact PerfectLocal.of_iso p ⟨i,j,rfl,rfl⟩

lemma atlas_team (g : Y ⟶ X) (h : FpqcSurj g)
    (t : Team (L.pull (G.restrictMap g)) (M.pull (G.restrictMap g))) : Team L M := by
  refine team_one _ (atlas_bij h) ?_ t
  intro X' G' _ _ f v c d test
  let l := pb.snd g f
  have := restrict_perfect (p := p) G' l
  apply (atlas_bij (h.base (pb.isPullback g f))).1
  exact test _ (((G'.restrictMap l).trans v).lift (pb.fst g f) (pb.condition ..))
    (pb.condition ..).symm rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
