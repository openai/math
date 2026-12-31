module

import OAI.NumberTheory.Langlands.AG.UniversallyClosed
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Glow
public import OAI.NumberTheory.Langlands.AG.GD.TileAPI
public import OAI.NumberTheory.Langlands.AG.DimAPI
public import OAI.NumberTheory.Langlands.AG.ProperDescent
import OAI.NumberTheory.Langlands.AG.GD.TileCover

/-!
# Grafting a shade from a closed set
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker

open AG


open _root_.CategoryTheory Set Space

variable {k : Type} [Field k] [ChartDimAPI k]
variable {X Y : Space k} {G : GD X} {H : GD Y}
variable {L : EPicR G} {Z : Set X.Pt}

/-- A tile gives a shade on a closed set, nonvanishing off a
strictly smaller stable closed set. -/
lemma bud [GD.TileAPI k] (h : G.Tile L) (b : G.TileBase)
    (s : G.Stable Z) (c : IsClosed Z) (ne : Z.Nonempty) :
    ∃ Z' : Set X.Pt, G.Stable Z' ∧ IsClosed Z' ∧ Z' ⊂ Z ∧
      EPicR.Shade (EPicR.pull (G.redMap Z) L) (ptMap (X.red Z).ι ⁻¹' Z'ᶜ) := by
  obtain ⟨W,w,_,cov⟩ := (h.red b s c).cover (b.red s c.isLocallyClosed)
    (G.red Z).stable_univ isOpen_univ
  let i := (X.red Z).ι
  have r : range (ptMap i) = Z := range_red _
  have nn : W.Nonempty := by
    obtain ⟨_,x,rfl⟩ : (range (ptMap i)).Nonempty := r.symm ▸ ne
    by_contra! z
    exact GD.hull_min (show W ⊆ ∅ by simpa) isClosed_empty
      (G.red Z).stable_empty (cov (mem_univ x))
  have eq : ptMap i ⁻¹' (ptMap i '' Wᶜ) = Wᶜ := preimage_image_eq _ (injective_ptMap i)
  refine ⟨ptMap i '' Wᶜ,(b.cart_red s c.isLocallyClosed).image w.stable.compl,
    (b.obj.red_closed c).universallyClosed.isClosedMap _ w.isOpen.isClosed_compl,
    ⟨fun x hx => r.subset (image_subset_range _ _ hx),fun e => ?_⟩,?_⟩
  · obtain ⟨x,hx⟩ := nn
    exact eq.subset (show x ∈ _ from e (r.subset (mem_range_self x))) hx
  · rw [preimage_compl,eq,compl_compl]
    exact w

variable {f : Y ⟶ X}

omit [ChartDimAPI k] in
/-- Pull a shade on a closed set to view with a new model. -/
lemma fetch_red (F : H.Map G f) {U : Set X.Pt}
    (h : EPicR.Shade (EPicR.pull (G.redMap Z) L) (ptMap (X.red Z).ι ⁻¹' U)) :
    EPicR.Shade (EPicR.pull (H.redMap (ptMap f ⁻¹' Z)) (EPicR.pull F L))
      (ptMap (Y.red (ptMap f ⁻¹' Z)).ι ⁻¹' (ptMap f ⁻¹' U)) := by
  let T := ptMap f ⁻¹' Z
  let j := (Y.red T).ι
  have range : Set.range (ptMap (j ≫ f)) ⊆ Z := by
    rintro _ ⟨x,rfl⟩
    rw [ptMap_comp]
    exact (range_red T).subset (mem_range_self x)
  obtain ⟨g,e⟩ := (reduced_red T).exists_red_lift _ range
  let J := (H.redMap T).trans F
  let D := J.lift g e
  have pre : ptMap g ⁻¹' (ptMap (X.red Z).ι ⁻¹' U) =
      ptMap j ⁻¹' (ptMap f ⁻¹' U) := by
    ext
    simp only [mem_preimage,← ptMap_comp,e]
  have r := h.pull D
  rw [← EPicR.pull_comp, GD.pull_eq _ J e rfl,pre] at r
  rw [← EPicR.pull_comp]
  exact r

lemma splice [ProperDescent k] {A U : Set X.Pt} {P : EPicR G}
    (b : G.TileBase) (r : RealCoeff.Rational L)
    (s : G.Stable Z) (c : IsClosed Z) (sub : A ⊆ Z)
    (h : EPicR.Shade (EPicR.pull (G.redMap Z) L) (ptMap (X.red Z).ι ⁻¹' U))
    (g : P.Shade A) :
    EPicR.Shade (L+P) (U ∩ A) := by
  have w := h.add (g.pull (G.redMap Z))
  rw [← map_add, ← preimage_inter] at w
  have t := GD.shade_extend b (r.add g.rational) c s g.isOpen.isClosed_compl
    (fun _ => or_iff_not_imp_left.mpr (fun hz hx => hz (sub hx))) w (by
      rw [compl_compl]; exact fun _ hx => hx.2)
  rwa [image_preimage_eq_inter_range,range_red,
    inter_eq_self_of_subset_left (inter_subset_right.trans sub)] at t

lemma graft [ProperDescent k] (F : H.Map G f) (b : H.TileBase)
    {A : Set Y.Pt} {U : Set X.Pt} {P : EPicR H} (r : RealCoeff.Rational L)
    (s : G.Stable Z) (c : IsClosed Z) (sub : A ⊆ ptMap f ⁻¹' Z)
    (h : EPicR.Shade (EPicR.pull (G.redMap Z) L) (ptMap (X.red Z).ι ⁻¹' U))
    (g : P.Shade A) :
    EPicR.Shade (EPicR.pull F L + P) ((ptMap f ⁻¹' U) ∩ A) :=
  splice b (pull_rational r F) (s.preimage F) (c.preimage (continuous_ptMap _))
    sub (fetch_red F h) g

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker
