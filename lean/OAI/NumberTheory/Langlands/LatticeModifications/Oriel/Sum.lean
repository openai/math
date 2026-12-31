module
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Dock

/-! # An additivity lemma for witnessing a family of subobjects -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel
open _root_.CategoryTheory Category Preadditive


variable {D : Type} [Category D] [Preadditive D] {ι : Type} [Fintype ι]
  {C : TriCat.{0}} {P : Price C} {r : ℝ}

variable {p : D} {q : ι → D} (u : ∀ i, p ⟶ q i) (v : ∀ i, q i ⟶ p)
  (e : ∑ i, u i ≫ v i = 𝟙 p)

include e

private lemma tot (X : D ⥤ C) [X.Additive] :
    ∑ i, X.map (u i) ≫ X.map (v i) = 𝟙 (X.obj p) := by
  simp only [← X.map_comp,← X.map_sum,e,X.map_id]

private lemma through (N : D ⥤ C) [N.Additive]
    {Y Z : C} (f : Y ⟶ N.obj p) (g : Z ⟶ N.obj p)
    (h : ∀ i, Leads ((f ≫ N.map (u i)) ≫ N.map (v i)) g) :
    Leads f g := by
  choose a s using h
  refine ⟨∑ i, a i, ?_⟩
  simp only [sum_comp, ← s,assoc, ← comp_sum, tot u v e, comp_id]


private lemma detect {X N : D ⥤ C} [X.Additive] (f : X ⟶ N)
    (hi : ∀ i, Inlet P r (f.app (q i)))
    {g h : X.obj p ⟶ X.obj p}
    (k : g ≫ f.app p = h ≫ f.app p) : g = h := by
  have a (i j) : X.map (v i) ≫ g ≫ X.map (u j) = X.map (v i) ≫ h ≫ X.map (u j) := by
    apply (hi j).ext (hi i).high
    simp only [assoc,f.naturality, ← assoc g, k]
  have t := tot u v e X
  have b (j) : g ≫ X.map (u j) = h ≫ X.map (u j) := by
    rw [← id_comp (g ≫ _), ← id_comp (h ≫ _), ← t]
    simp only [sum_comp, assoc, a]
  rw [← comp_id g, ← comp_id h, ← t]
  simp only [comp_sum, ← assoc, b]

omit e in
private lemma pass {X Y Z T : C} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : Leads f g) (t : Z ⟶ T) : Leads (f ≫ t) (g ≫ t) := by
  obtain ⟨_,rfl⟩ := h
  exact ⟨_,assoc ..⟩


theorem by_total {X N : D ⥤ C} [X.Additive] [N.Additive] (f : X ⟶ N)
    {Z : C} {Y : ι → C} {g : Z ⟶ N.obj p}
    {l : ∀ i, Y i ⟶ N.obj (q i)}
    (mono : Inlet P r g) (sub : ∀ i, Inlet P r (l i))
    (up : ∀ i, Leads (g ≫ N.map (u i)) (l i))
    (down : ∀ i, Leads (l i ≫ N.map (v i)) g)
    (at_i : ∀ i, Same (f.app (q i)) (l i)) :
    Same (f.app p) g := by
  have nat {a b} (t : a ⟶ b) : Leads (f.app a ≫ N.map t) (f.app b) :=
    ⟨_, (f.naturality t).symm⟩
  obtain ⟨d,hd⟩ : Leads (f.app p) g :=
    through u v e N _ _ fun i =>
      (pass ((nat _).trans (at_i i).leads) _).trans (down i)
  obtain ⟨b,hb⟩ : Leads g (f.app p) :=
    through u v e N _ _ fun i =>
      (pass ((up i).trans (at_i i).symm.leads) _).trans (nat _)
  refine ⟨⟨d,b,?_,?_⟩,hd⟩
  · apply detect u v e f fun i => (sub i).of_same (at_i i).symm
    rw [assoc, ← hb,id_comp,← hd]
  · apply mono.ext mono.high
    rw [assoc, ← hd,id_comp,← hb]

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel

