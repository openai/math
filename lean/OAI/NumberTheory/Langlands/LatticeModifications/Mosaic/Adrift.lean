module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Sail
import OAI.NumberTheory.Langlands.AG.Space.AlgPoint

/-!
# Unique directions off the tile
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.CategoryTheory AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {w : List (Step n E)} {X : Space k} {A B : CommAlgCat.{0} k}

namespace Mosaic
open QC Pennon

variable [Finite E] [Grass.API]

variable (a : Mosaic w)
variable {K : Type} [Field K] [Algebra k K] [PerfectRing K p]

omit [Finite E] [Grass.API] in
private lemma unique_line {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (v : V) (hv : v ≠ 0) : ∃! l : Subline F V, v ∈ l.sub := by
  let f := LinearMap.toSpanSingleton F V v
  have hi : Function.Injective f :=
    fun _ _ e => sub_eq_zero.mp ((smul_eq_zero.mp (show f (_ - _) = 0 from
      (map_sub ..).trans (sub_eq_zero.mpr e))).resolve_right hv)
  have hs : LeftSplit f := by
    obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
    exact ⟨g,DFunLike.congr_fun hg⟩
  refine ⟨Subline.range (HasRank.self F) hs,⟨1,one_smul ..⟩,fun l hl =>
    (Subline.unique _ ?_).symm⟩
  rintro _ ⟨t,rfl⟩
  exact l.sub.smul_mem t hl

lemma gyre_off (x : chain p k w (CommAlgCat.of k K)) (h : ¬ a.Hits x) :
    ∃! y, (a.passage p k).app y = x := by
  rw [hits_iff_heading] at h
  obtain ⟨l,hl,hu⟩ := unique_line _ h (F := K)
  have s : point (X := a.bearings p k) ⟨x,l⟩ ⊥ ∈ a.sound p k :=
    (a.fits_sound _).mpr ⟨hl,fun hx => False.elim (h ((a.hits_iff_heading x).mp hx))⟩
  obtain ⟨y,e⟩ := a.gyre_surj ⟨x,l⟩ (fun q => by rw [Subsingleton.elim q ⊥]; exact s)
  refine ⟨y,congrArg Sigma.fst e,fun z hz => a.gyre_inj (Eq.trans ?_ e.symm)⟩
  change (a.passage p k).app z = x at hz
  subst x
  exact congrArg (Sigma.mk _) (hu _ (a.sail_sheet z))

variable (p k)
lemma gyre_cover (x : (chain p k w).Pt) :
    x ∈ Set.range (ptMap (a.passage p k)) ∨ x ∈ Set.range (ptMap (a.tileChain p k)) := by
  obtain ⟨_,_,_,_,_,_,y,rfl⟩ := pointAlgPerfect p x
  by_cases h : a.Hits y
  · exact Or.inr ⟨point (X := a.tile p k) ⟨_,h⟩ ⊥, ptMap_point ..⟩
  · obtain ⟨z,rfl⟩ := (a.gyre_off _ h).exists
    exact Or.inl ⟨_,ptMap_point _ z ⊥⟩

lemma gyre_overlaps :
    let g := a.passage p k
    ∀ x : (pb g g).Pt, x ∈ Set.range
      (ptMap (pb.lift (𝟙 _) (𝟙 _) (f := g) (g := g) rfl)) ∨
      ptMap (pb.fst g g ≫ g) x ∈ Set.range (ptMap (a.tileChain p k)) := by
  intro g x
  obtain ⟨_,_,_,_,_,_,⟨⟨u,v⟩,e⟩,rfl⟩ := pointAlgPerfect p x
  by_cases h : a.Hits (g.app u)
  · erw [ptMap_point]
    exact Or.inr ⟨point (X := a.tile p k) ⟨_,h⟩ ⊥, ptMap_point ..⟩
  · obtain rfl : u = v := (a.gyre_off _ h).unique rfl e.symm
    exact Or.inl ⟨point u ⊥,ptMap_point ..⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
