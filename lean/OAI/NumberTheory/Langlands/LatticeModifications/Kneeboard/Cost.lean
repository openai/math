module

public import OAI.NumberTheory.Langlands.DG.DGCat.TR
public import OAI.NumberTheory.Langlands.DG.DGCat.Biprod
public import OAI.NumberTheory.Langlands.DG.DGCat.ShiftTri
import OAI.NumberTheory.Langlands.DG.DGCat.Oct
import OAI.NumberTheory.Langlands.DG.DGCat.Axioms

/-!
# Calculus of object support and cone costs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kneeboard

open CategoryTheory Limits DG DGCat


variable {E : DGCat.{0}} [Stable E]

open scoped ZeroObject

lemma tri_inl (X Y : E.Obj) :
    E.Tri (biprod.inl : X ⟶ X ⊞ Y) biprod.snd :=
  E.triCat.biprod_tri X Y

lemma tri_inr (X Y : E.Obj) :
    E.Tri (biprod.inr : Y ⟶ X ⊞ Y) biprod.fst := by
  apply (tri_inl Y X).via_iso (Iso.refl _) (biprod.braiding Y X) (Iso.refl _) <;>
    simp [biprod.braiding]
  ext <;> simp

lemma full_zero (X Y : E.Obj) :
    E.FullTri (0 : X ⟶ Y) (biprod.inr : Y ⟶ E.S.obj X ⊞ Y) biprod.fst := by
  apply rotate_iff.mpr
  rw [Functor.map_zero, neg_zero]
  obtain ⟨h, t⟩ := (tri_inr (E.S.obj X) Y).full
  have : h = 0 := by
    apply (cancel_epi (biprod.fst (Y := Y))).mp
    rw [t.rotate.tri.comp_zero, comp_zero]
  rwa [← this]

structure Tariff (E : DGCat.{0}) [Stable E] where
  pays : ℕ → E.Obj → Prop
  zero (k) : pays k 0
  raised {X k l} : pays k X → k ≤ l → pays l X
  combine {X Y Z k} (f : Z ⟶ X) (g : Z ⟶ Y) (i : X ⟶ Z) (j : Y ⟶ Z) :
    pays k X → pays k Y → f ≫ i + g ≫ j = 𝟙 Z → pays k Z
  shift (n : ℤ) (k X) : pays k ((E.shiftF n).h.obj X) ↔ pays k X
  triangle {X Y Z k l} {f : X ⟶ Y} {g : Y ⟶ Z} :
    E.Tri f g → pays k X → pays l Z → pays (k+l) Y

namespace Tariff

variable (T : Tariff E) {k l : ℕ} {X Y Z : E.Obj}

lemma iso (e : X ≅ Y) (h : T.pays k X) : T.pays k Y :=
  T.combine e.inv 0 e.hom 0 h h (by simp)

lemma sum (h : T.pays k X) (h' : T.pays k Y) : T.pays k (X ⊞ Y) :=
  T.combine _ _ _ _ h h' biprod.total

def Cost (k : ℕ) (f : X ⟶ Y) : Prop :=
  ∀ ⦃Z⦄ ⦃g : Y ⟶ Z⦄, E.Tri f g → T.pays k Z

lemma via {f : X ⟶ Y} {g : Y ⟶ Z} (t : E.Tri f g)
    (h : T.pays k Z) : T.Cost k f := by
  intro _ _ t'
  obtain ⟨e, -⟩ := t.compare t'
  exact T.iso e h

lemma via_fiber {f : X ⟶ Y} {g : Y ⟶ Z} (t : E.Tri f g) :
    T.Cost k g ↔ T.pays k X := by
  rw [← T.shift 1]
  obtain ⟨_, t⟩ := t.full
  exact ⟨fun h => h t.rotate.tri, T.via t.rotate.tri⟩

lemma cost_iso (e : X ≅ Y) : T.Cost k e.hom := by
  refine T.via (g := 0) ?_ (T.zero k)
  exact (FullTri.id_triangle X).tri.via_iso (.refl _) e (.refl _) (by simp) (by simp)

lemma cost_id : T.Cost k (𝟙 X) := T.cost_iso (.refl _)

lemma cost_inl (h : T.pays k Y) : T.Cost k (biprod.inl : X ⟶ X ⊞ Y) :=
  T.via (tri_inl X Y) h

lemma cost_inr (h : T.pays k X) : T.Cost k (biprod.inr : Y ⟶ X ⊞ Y) :=
  T.via (tri_inr X Y) h

variable {T} {f : X ⟶ Y} {g : Y ⟶ Z}

lemma Cost.raised (h : T.Cost k f) (hle : k ≤ l) : T.Cost l f :=
  fun _ _ t => T.raised (h t) hle

lemma Cost.fiber (h : T.Cost k g) (t : E.Tri f g) : T.pays k X :=
  (T.via_fiber t).mp h

lemma Cost.shift (h : T.Cost k f) (n) : T.Cost k ((E.shiftF n).h.map f) := by
  obtain ⟨_, _, t⟩ := Tri.cone_exists f
  exact T.via ((E.shiftF n).exact t) ((T.shift ..).mpr (h t))

lemma Cost.then_iso (h : T.Cost k f) (e : Y ≅ Z) : T.Cost k (f ≫ e.hom) := by
  intro _ j t
  exact h (t.via_iso (g' := e.hom ≫ j) (.refl _) e.symm (.refl _) (by simp) (by simp))

lemma Cost.comp (h : T.Cost k f) (h' : T.Cost l g) : T.Cost (k+l) (f ≫ g) := by
  intro _ _ t
  obtain ⟨_, _, t₁⟩ := Tri.cone_exists f
  obtain ⟨_, _, t₂⟩ := Tri.cone_exists g
  obtain ⟨_, _, t₃, -⟩ := t₁.oct t₂ t
  exact T.triangle t₃ (h t₁) (h' t₂)

lemma Cost.cancel (h : T.Cost k f) (h' : T.Cost l (f ≫ g)) : T.Cost (l+k) g := by
  intro _ _ t
  obtain ⟨_, _, t₁⟩ := Tri.cone_exists f
  obtain ⟨_, _, t₂⟩ := Tri.cone_exists (f ≫ g)
  obtain ⟨_, _, t₃, -⟩ := t₁.oct t t₂
  obtain ⟨_, t₃⟩ := t₃.full
  exact T.triangle t₃.rotate.tri (h' t₂) ((T.shift 1 ..).mpr (h t₁))

lemma via_totalIso {f : Z ⟶ X} {g : Z ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z}
    (h : T.pays k X) (h' : T.pays k Y)
    (htot : IsIso (f ≫ i + g ≫ j)) : T.pays k Z := by
  let u := inv (f ≫ i + g ≫ j)
  refine T.combine f g (i ≫ u) (j ≫ u) h h' ?_
  rw [← Category.assoc, ← Category.assoc, ← Preadditive.add_comp]
  exact IsIso.hom_inv_id _

lemma Cost.map {X' Y'} {f' : X' ⟶ Y'}
    (h : T.Cost k f) (h' : T.Cost k f') :
    T.Cost k (biprod.map f f') := by
  intro Z g t
  obtain ⟨p, t⟩ := t.full
  obtain ⟨Z₁, g₁, p₁, t₁⟩ := exists_fullTri f
  obtain ⟨Z₂, g₂, p₂, t₂⟩ := exists_fullTri f'
  obtain ⟨l, hl, hl'⟩ := t.complete t₁ _ _ (biprod.map_fst f f')
  obtain ⟨r, hr, hr'⟩ := t.complete t₂ _ _ (biprod.map_snd f f')
  obtain ⟨i, hi, hi'⟩ := t₁.complete t _ _ (biprod.inl_map f f').symm
  obtain ⟨j, hj, hj'⟩ := t₂.complete t _ _ (biprod.inr_map f f').symm
  apply via_totalIso (f := l) (g := r) (i := i) (j := j) (h t₁.tri) (h' t₂.tri)
  apply t.unipotent
  · rw [Preadditive.comp_add, ← Category.assoc g, ← Category.assoc g, hl, hr,
      Category.assoc, Category.assoc, hi, hj, ← Category.assoc, ← Category.assoc,
      ← Preadditive.add_comp, biprod.total, Category.id_comp]
  · rw [Preadditive.add_comp, Category.assoc, Category.assoc, ← hi', ← hj',
      ← Category.assoc, ← Category.assoc, ← hl', ← hr',
      Category.assoc, Category.assoc, ← Preadditive.comp_add,
      ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add,
      biprod.total, E.S.map_id, Category.comp_id]

end Tariff
end OAI.NumberTheory.Langlands.LatticeModifications.Kneeboard
