module

public import OAI.NumberTheory.Langlands.AG.MorphismsDefs
import OAI.NumberTheory.Langlands.AG.Affine
import OAI.NumberTheory.Langlands.AG.SpaceOpen

/-! Probing diagonals. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark

open Langlands
open _root_.CategoryTheory Langlands.AG Space

variable {k : Type} [CommRing k] {X Y : Space k} {i : X ⟶ Y} {A B : CommAlgCat.{0} k}

variable {f : A ⟶ B}

lemma probe_closed (hi : ClosedImm i) (hf : Function.Injective f)
    {x : X B} {y : Y A} (h : i.app x = Y.map f y) :
    ∃ z, i.app z = y := by
  obtain ⟨C,g,v,sq⟩ := hi.affine.exists_sq (ofPoint y)
  obtain ⟨t,_,e⟩ := sq.exists_app x f h
  change C ⟶ B at t
  change g ≫ t = f at e
  have hg : Function.Injective g :=
    fun _ _ h => hf (by rw [← e]; exact congrArg t h)
  let e := AlgEquiv.ofBijective g.hom ⟨hg,hi.ring sq⟩
  let j : C ⟶ A := CommAlgCat.ofHom e.symm.toAlgHom
  have hj : g ≫ j = 𝟙 _ := by ext a; exact e.symm_apply_apply a
  refine ⟨v.app j, ?_⟩
  change (v ≫ i).app j = _
  rw [sq.w]
  change Y.map (g ≫ j) y = y
  rw [hj, Y.map_id]

lemma probe_immersion (hi : Immersion i)
    {x : X B} {y : Y A} (h : i.app x = Y.map f y) :
    ∃ U : Set (PrimeSpectrum A), IsOpen U ∧ Set.range (primeMap f) ⊆ U ∧
      ∀ {C : CommAlgCat.{0} k} (g : A ⟶ C) (p : C ⟶ B),
      Set.range (primeMap g) ⊆ U → g ≫ p = f → Function.Injective p →
      ∃ z, i.app z = Y.map g y := by
  obtain ⟨Z,c,o,hc,ho,rfl⟩ := hi
  have := ho.mono
  refine ⟨_,ho.isOpenMap.isOpen_range.preimage (continuous_point y), ?_, ?_⟩
  · rintro _ ⟨q,rfl⟩
    exact ⟨point (c.app x) q, by rw [ptMap_point,← comp_app,h,point_map]⟩
  · intro C g p hg e hp
    obtain ⟨v,w⟩ := ho.exists_lift (ofPoint (Y.map g y)) (by
      rw [range_ptMap_ofPoint]; rintro _ ⟨q,rfl⟩; rw [point_map]
      exact hg ⟨q,rfl⟩)
    let t := v.app (𝟙 _)
    have ht : o.app t = Y.map g y := by
      change (v ≫ o).app _ = _; rw [w]
      exact Y.map_id _
    have et : c.app x = Z.map p t := by
      apply app_injective o
      rw [o.naturality,ht,← Y.map_comp,e]
      exact h
    obtain ⟨z,hz⟩ := probe_closed hc hp et
    exact ⟨z,by rw [comp_app,hz,ht]⟩

lemma probe_separated (hi : Separated i) (hf : Function.Injective f)
    {x y : X A} (e : i.app x = i.app y) (h : X.map f x = X.map f y) :
    x = y := by
  have w : (diagonal i).app (X.map f x) = (pb i i).map f ⟨(x,y),e⟩ :=
    Subtype.ext (Prod.ext rfl h)
  obtain ⟨z,hz⟩ := probe_closed hi.diagonal hf w
  exact (congrArg (·.1.1) hz).symm.trans (congrArg (·.1.2) hz)

lemma probe_diag (ht : Immersion (diagonal (toPt X)))
    {x y : X A} (h : X.map f x = X.map f y) :
    ∃ U : Set (PrimeSpectrum A), IsOpen U ∧ Set.range (primeMap f) ⊆ U ∧
      ∀ {C : CommAlgCat.{0} k} (g : A ⟶ C) (p : C ⟶ B),
      Set.range (primeMap g) ⊆ U → g ≫ p = f → Function.Injective p →
      X.map g x = X.map g y := by
  have w : (diagonal (toPt X)).app (X.map f x) =
      (pb _ _).map f ⟨(x,y),rfl⟩ := Subtype.ext (Prod.ext rfl h)
  obtain ⟨U,ho,hu,e⟩ := probe_immersion ht w
  refine ⟨U,ho,hu, ?_⟩
  intro C g p a b c
  obtain ⟨z,hz⟩ := e g p a b c
  exact (congrArg (·.1.1) hz).symm.trans (congrArg (·.1.2) hz)

lemma probe_of_surj (ht : Immersion (diagonal (toPt X)))
    (hf : Function.Injective f) (hs : Function.Surjective (primeMap f)) :
    Function.Injective (X.map f) := by
  intro x y h
  obtain ⟨U,_,hu,e⟩ := probe_diag ht h
  simpa only [X.map_id] using e (𝟙 _) f (fun q _ => hu (hs q)) (Category.id_comp _) hf

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark
