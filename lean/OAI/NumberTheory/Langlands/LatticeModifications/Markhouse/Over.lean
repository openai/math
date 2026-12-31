module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Inlet

/-!
# Positive readings of arrows

Carry a marked reading (evaluation of an arrow into a generator,
through a chosen frame coordinate) across both identifications:
native to native, then native to official Monitor.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Markhouse

open CategoryTheory Oriel

private theorem splice
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (L : C ⥤ E) (F : C ⥤ D) (R : D ⥤ E)
    (i : F ⋙ R ≅ L)
    {X Y : C} {Z : D} (e : F.obj Y ⟶ Z)
    {U V : E} (l : L.obj Y ⟶ U) (r : R.obj Z ⟶ V)
    (a : V ⟶ U)
    (sq : i.hom.app Y ≫ l = R.map e ≫ r ≫ a)
    (f : X ⟶ Y) :
    Same (R.map (F.map f ≫ e) ≫ r ≫ a) (L.map f ≫ l) := by
  have k := (Same.of_iso (F ⋙ R) L i f).post l
  rw [R.map_comp, Category.assoc, ← sq]
  rw [Category.assoc] at k
  exact k

/- Transport the asserted reading in coordinates `k`
(on the left) into the raw frame on the right.
The arrow `g` need not be monic here. -/
private theorem reline
    {H E : Type*} [Category* H] [Category* E]
    (T : H ⥤ E) {X Y Y' X' : E} {V U A B : H}
    (j : V ≅ U) (k : U ≅ A)
    {f : X ⟶ Y} {l : Y ⟶ T.obj U} {m : Y' ⟶ T.obj V}
    {f' : X' ⟶ Y'}
    (pin : Same (f' ≫ m ≫ T.map j.hom) (f ≫ l))
    (g : B ⟶ A) (read : Same (f ≫ l ≫ T.map k.hom) (T.map g)) :
    Same (f' ≫ m) (T.map (g ≫ k.inv ≫ j.inv)) := by
  have h := pin.post (T.map k.hom)
  rw [Category.assoc, Category.assoc, Category.assoc] at h
  have e := (h.trans read).post (T.map (k.inv ≫ j.inv))
  simpa only [Category.assoc, ← T.map_comp, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id, T.map_id, Category.comp_id] using e


/-- Marked arrow reading across two identifications.

* Left category `C`, evaluation `L` (marked over `T.obj U`).
* Right category `D`, native evaluation `R` (marked over `T.obj V`).
* On `D`, also official evaluation `M` (marked over the same value).
* `sq`: pin for the first identification; `pin`: for the second.
* `read`: the asserted arrow reading on the left,
  in explicit coordinates `A` (through `k`).
  In particular, `g` is what the marked reading sees.

Yields: the actual official evaluation of the arrow on the right,
with its mark. In particular if `g` is monic,
the obtained reading again sees a monomorphism (i.e. again reads the
T-image of a monomorphism; no assumption on T preserving monics). -/
theorem over
    {C D H E : Type*} [Category* C] [Category* D] [Category* H] [Category* E]
    (L : C ⥤ E) (F : C ⥤ D) (R M : D ⥤ E) (T : H ⥤ E)
    (i : F ⋙ R ≅ L) (s : R ≅ M)
    {Y : C} {Z : D} (e : F.obj Y ⟶ Z)
    {U V : H} (j : V ≅ U)
    (l : L.obj Y ⟶ T.obj U)
    (r : R.obj Z ⟶ T.obj V) (m : M.obj Z ⟶ T.obj V)
    (sq : i.hom.app Y ≫ l = R.map e ≫ r ≫ T.map j.hom)
    (pin : s.hom.app Z ≫ m = r)
    {X : C} (f : X ⟶ Y)
    {A B : H} (k : U ≅ A) (g : B ⟶ A)
    (read : Same (L.map f ≫ l ≫ T.map k.hom) (T.map g)) :
    Same (M.map (F.map f ≫ e) ≫ m) (T.map (g ≫ k.inv ≫ j.inv)) := by
  have h := splice L F R i e l r (T.map j.hom) sq f
  have k₁ := reline T j k h g read
  have k₂ := (Same.of_iso R M s (F.map f ≫ e)).post m
  rw [Category.assoc, pin] at k₂
  exact k₂.symm.trans k₁

end OAI.NumberTheory.Langlands.LatticeModifications.Markhouse
