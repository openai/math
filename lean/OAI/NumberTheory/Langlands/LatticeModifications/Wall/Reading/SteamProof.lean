module
import OAI.NumberTheory.Langlands.AG.Immersion
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.ClosedReduced
import OAI.NumberTheory.Langlands.AG.SpaceOpen
public import OAI.NumberTheory.Langlands.AG.MiniEtale.MiniEtaleTether
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading.WeightAtlas.WheelCap

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading

open Langlands
open Langlands.AG Space _root_.CategoryTheory

variable {k : Type} [Field k] {X Y : Space k}

private lemma mini_range {f : X ⟶ Y} (hx : Charted X) (hf : MiniEtale f) :
    IsOpen (Set.range (ptMap f)) := by
  obtain ⟨U,u,hu,hs⟩ := hx.atlas
  rw [show Set.range (ptMap f) = Set.range (ptMap (u ≫ f)) from ?_]
  · obtain ⟨a,-,b⟩ := etale_iff.mp (hf hu).etale
    exact (a.isOpenMap b).isOpen_range
  · apply Set.Subset.antisymm
    · rintro _ ⟨x,rfl⟩
      obtain ⟨z,rfl⟩ := hs x
      exact ⟨z,ptMap_comp ..⟩
    · rintro _ ⟨z,rfl⟩
      exact ⟨_,(ptMap_comp ..).symm⟩

variable [MiniEtaleAPI k] [ChartDimAPI k]

public lemma sheer : WeightAtlas.Sheer k where
  cancel _ hy _ _ _ hb h := h.of_comp hb hy
  echo {X Y} hx hy {f} hf := by
    have s := pb.isPullback f f
    have hw := hx.pullback hx hy s
    have m : MiniEtale (diagonal f) :=
      .of_comp (.of_etale (ChartedAPI.etale_isIso (𝟙 _))) (hf.base hx hy hx s) hw
    have h : Immersion (diagonal f) :=
      Diag.of_comp Immersion hx.diagonal (g := toPt Y)
    let i := ((pb f f).onSet (Set.range (ptMap (diagonal f)))).ι
    have hi : OpenImm i := openImm_onSet (mini_range hx m)
    have e : Set.range (ptMap i) = _ := range_ptMap_onSet _
    obtain ⟨k,hk⟩ := h.exists_lift (hw.openImm hi).reduced i e.le
    intro U a b hab x he
    have t := pb.isPullback i (s.lift a b hab)
    refine ⟨_,_,hi.base t,?_,?_⟩
    · obtain ⟨z,hz⟩ : ptMap (s.lift a b hab) (ratPt x) ∈ Set.range (ptMap i) := by
        rw [e,ptMap_ratPt]
        refine ⟨ratPt (a.app x), ?_⟩
        rw [ptMap_ratPt]
        congr 1
        apply s.app_ext
        · rw [← comp_app (s.lift ..),s.lift_fst]
          rfl
        · rw [← comp_app (s.lift ..),s.lift_snd]
          exact he
      obtain ⟨w,-,h⟩ := t.exists_pt z _ hz
      exact ⟨w,h⟩
    · have a' := congrArg (fun g => pb.fst i (s.lift a b hab) ≫ g) hk
      have wa := congrArg (fun g => g ≫ pb.fst f f) (a'.trans t.w)
      have wb := congrArg (fun g => g ≫ pb.snd f f) (a'.trans t.w)
      simp only [Category.assoc,s.lift_fst,s.lift_snd] at wa wb
      exact wa.symm.trans wb

public lemma steam [ChowBM k] [Biv (Space k)] [ChartChow k] [ECyAPI k] : Steam k where
  base hx hy hu ht _ _ _ s := hu.base hy hx ht s
  dim hx hy hu := hu.dimLE hy hx
  valid hx hy hu := hu.tether hy hx
  pull_comp hu hv _ z := (hu.pull_comp hv z).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading
