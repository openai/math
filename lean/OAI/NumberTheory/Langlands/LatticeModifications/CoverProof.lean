module

public import OAI.NumberTheory.Langlands.LatticeModifications.BranchGeometry
public import OAI.NumberTheory.Langlands.LatticeModifications.Cocompact
public import OAI.NumberTheory.Langlands.LatticeModifications.J.Const
import OAI.NumberTheory.Langlands.LatticeModifications.Ratio
import OAI.NumberTheory.Langlands.LatticeModifications.MarkedPole
import OAI.NumberTheory.Langlands.AG.Space.PointValues

/-! Cocompactness of J-action via basic radius bound. -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Langlands
open Langlands.AG Space uBranch

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {X : Space k} {σ : Equiv.Perm E} {w : List (Step n E)}
  {a : ℕ}


lemma markCover [Finite E] [BasicMarkAPI p k n E] [IsAlgClosed k] :
    MarkCover p k n E where
  cover σ w := by
    obtain ⟨a,ha⟩ := BasicMarkAPI.bound (p := p) (k := k) σ w
    refine ⟨a, fun x => ?_⟩
    let i := taut ⊤ ⊤ (𝟙 (marked p k σ w)) ≫ pb.fst ..
    let f := i ≫ uBranch.atlas ..
    have h : ptMap f x ∈ uAtlas.basic p k σ w ⊤ :=
      ⟨ptMap i x, by simp [f]⟩
    have h' : x ∈ ptMap f ⁻¹' Set.range _ := ha h
    rw [← (pb.isPullback ..).range_ptMap] at h'
    obtain ⟨z,rfl⟩ := h'
    obtain ⟨K, _, _, _, _, t, rfl⟩ := pointPerfect p z
    rcases t with ⟨⟨y, ⟨⟨d,u⟩,hu⟩⟩,e⟩
    change (uBranch.atlas ..).app (i.app y) = (uBranch.atlas ..).app d at e
    obtain ⟨j,hj⟩ := ratio e
    obtain ⟨j,rfl⟩ := (J.map_const_bijective k).surjective j
    erw [ptMap_point]
    refine ⟨j, point u ⊥, ?_⟩
    rw [ptMap_point, ptMap_point]
    congr 1
    exact ((result_ratio e j (by rw [J.point_eq]; exact hj)).trans hu).symm

end OAI.NumberTheory.Langlands.LatticeModifications
