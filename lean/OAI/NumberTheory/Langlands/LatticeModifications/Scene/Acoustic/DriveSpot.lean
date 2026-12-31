module

public import OAI.NumberTheory.Langlands.DG.Graph.Carriage.Driver.DriveHalo
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Spotlight
public import OAI.NumberTheory.Langlands.DG.Score
public import OAI.NumberTheory.Langlands.ModuleSlide

/-! # Ride upstairs through a detector -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene.Acoustic

open _root_.CategoryTheory DG

variable {ι : Type} {L : Lab ι} {A : Scene L} {m : Seal.Mode}
  {D : DGCat.{0}} [Stable D] {B : Ac.{0}} [Tensor B]
  {q : Lab.Prices ι D} {r : ℝ} {i : (A.sec m).C ⟶ D}
  {t : Play D B} {k : A.seed.Carriage B}

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj
set_option backward.isDefEq.lazyProjDelta false

lemma drive [SealLaw]
    (s : A.Acoustic m)
    (c : L.Clear m q)
    (hi : A.Runs m q r i)
    (access : ∀ a, L.Access q q (t.obj a))
    (sound : t.orch.Sound)
    (d : k.Driver ((A.gen m).trace.post (acFunctor i.h)) t.orch) :
    ∃ e : Performance (A.sec m).C B, k.Rides (A.gen m).trace e.action ∧
      e.action.Slide t.action (acFunctor i.h) := by
  obtain ⟨w⟩ := s.spotlight c hi (t := t.concert)
    (fun a => (t.concert_actor a).symm ▸ access a) d.good (fun _ => sound _)
  have m := w.pair.modData w.play.sound sound
  refine ⟨w.play,d.rides w.pair w.near (fun edge => ?_),⟨⟨m.move,m.natural⟩⟩⟩
  have b := s.booth c hi
  exact b.sharp (.inr ⟨edge⟩) b.id b.id

end OAI.NumberTheory.Langlands.LatticeModifications.Scene.Acoustic
