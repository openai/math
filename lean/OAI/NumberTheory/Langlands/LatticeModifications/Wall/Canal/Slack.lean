module

public import OAI.NumberTheory.Langlands.AG.MiniEtale
public import OAI.NumberTheory.Langlands.AG.ChartBuild.SmallCovers

/-!
# # After base change, onto piece of a mini-étale map is locally split
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space

variable {k : Type} [Field k] [ChartedAPI k]
  {A B Z C : Space k} {a : A ⟶ B} {f : Z ⟶ B}

lemma slack (cz : Charted Z) (mf : MiniEtale f)
    {i : C ⟶ pb a f} (e : Etale i)
    (s : Function.Surjective (ptMap (i ≫ pb.fst ..))) : FpqcSurj (i ≫ pb.fst ..) := by
  obtain ⟨U,u,cu,su⟩ := cz.atlas
  have onto := ChartBuild.etaleSurj cu.etale su
  have q := pb.isPullback u (pb.snd a f)
  let b := pb.snd u (pb.snd a f)
  have cover : FpqcSurj b := onto.base q
  have q' := pb.isPullback i b
  let v := pb.fst i b
  have so : Function.Surjective (ptMap v) := (cover.base q'.flip).pt
  have eb := ChartedAPI.etale_base (mf cu).etale
    (q.paste_vert (pb.isPullback a f).flip)
  have et : Etale (pb.fst i b ≫ i ≫ pb.fst a f) := by
    rw [← Category.assoc,q'.w, Category.assoc]
    exact ChartedAPI.etale_comp (ChartedAPI.etale_base e q') eb
  have lift := ChartBuild.etaleSurj et (by
    intro x
    obtain ⟨y,hy⟩ := s x
    obtain ⟨z,rfl⟩ := so y
    exact ⟨z,(ptMap_comp ..).trans hy⟩)
  intro _ x
  refine (lift x).mono ?_
  rintro _ _ ⟨z,hz⟩
  exact ⟨v.app z,hz⟩
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
