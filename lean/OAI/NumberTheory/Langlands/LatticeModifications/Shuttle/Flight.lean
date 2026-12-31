module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Forward
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Predict

/-!
# Sweeps from a pre-bundling statement
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory DG

open DG.seq

variable {R D : DGCat.{0}} [Stable D]
variable (j : Enh R D) (P : Price D.triCat) (p : ℝ)

/-- Pre-bundling capture with explicit cells in the two predicates. -/
def Flight (accept gold : Diag seq R → Prop) (W : Diag seq R) : Prop :=
  ∀ (n : Type) [Finite n] (Y : n → Diag seq R) (_ : ∀ i, accept (Y i))
    (f : ∀ i, W ⟶ Y i),
    ∃ (W' : Diag seq R) (g : W ⟶ W'), Over j g ∧
      (∀ i, ∃ (y : Diag seq R) (s : Y i ⟶ y), Over j s ∧ accept y ∧
        ∃ t, f i ≫ s = g ≫ t) ∧
      ∃ (K : Diag seq R) (k : K ⟶ W'), gold K ∧
        Predict P p ((j.post seq).h.map k)

variable {j P p}

section
omit [Stable D]
variable {X Y Z : Diag seq R}

lemma Over.iso (f : X ⟶ Y) [IsIso f] : Over j f := fun _ => by infer_instance

lemma Over.comp {f : X ⟶ Y} {g : Y ⟶ Z} (u : Over j f) (v : Over j g) : Over j (f ≫ g) :=
  fun n => by
    have := u n
    have := v n
    rw [atV_comp, Functor.map_comp]
    infer_instance

end

variable [Stable R] [Stable (Scripts (P.Pres j))]
variable {B : TriCat.{0}} {good : B → Prop}

/-- Realization of the predicates by the target DG subcategory. -/
structure Dock (i : B ⥤ (Scripts (P.Pres j)).Obj) (good : B → Prop)
    (accept gold : Diag seq R → Prop) : Prop where
  inwards (Y : B) : ∃ Z, accept Z ∧ Nonempty ((i.obj Y).1 ≅ Z)
  out {Y} : accept Y → P.Pres j Y → ∃ Z, Nonempty ((i.obj Z).1 ≅ Y)
  best {Y} : gold Y → P.Pres j Y → ∃ Z, good Z ∧ Nonempty ((i.obj Z).1 ≅ Y)

omit [Stable R] in
private lemma base_ff (S : Diag seq R → Prop) :
    (inputs S).h.Full ∧ (inputs S).h.Faithful :=
  ⟨((seq ⤇ R).ι_qff S).full, ((seq ⤇ R).ι_qff S).faithful⟩

lemma Predict.apex_cut (dc : P.DirectComplete) (c : ScriptCone (P.Pres j) j)
    {K W : (Scripts (P.Pres j)).Obj} (k : K.1 ⟶ W.1)
    (h : Predict P p ((j.post seq).h.map k)) :
    ∃ Z, (Scripts (P.Pres j)).triCat.ext K W Z ∧
      P.High p (c.apex.h.obj K) ∧ P.Low p (c.apex.h.obj Z) := by
  let S := P.Pres j
  have := (base_ff S).1
  obtain ⟨k,rfl⟩ := (inputs S).h.map_surjective (X := K) (Y := W) k
  obtain ⟨Z,_,t⟩ := (Scripts (P.Pres j)).triCat.cone k
  obtain ⟨_,a⟩ := src_apex P dc c K K.2 (Iso.refl _)
  obtain ⟨_,b⟩ := src_apex P dc c W W.2 (Iso.refl _)
  obtain ⟨_,d⟩ := src_apex P dc c Z Z.2 (Iso.refl _)
  exact ⟨Z,t.ext,h.cut ((j.post seq).exact ((inputs S).exact t))
    a b d 0 (c.apex.exact t).ext⟩

private lemma fork {C : Type} [Category.{0} C] {W W₀ Y Z X R S : C} (e : W ≅ W₀)
    (f : W ⟶ Y) (r : Y ⟶ Z) (s : Z ⟶ R) (g : W₀ ⟶ X) (t : X ⟶ R) (v : R ⟶ S)
    (h : (e.inv ≫ f ≫ r) ≫ s = g ≫ t) : f ≫ ((r ≫ s) ≫ v) = (e.hom ≫ g) ≫ (t ≫ v) := by
  rw [Category.assoc e.hom, ← Category.assoc g, ← h]
  simp


-- Speed through definitional equalities of bundled script maps
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.lazyProjDelta false in
lemma Flight.capture (dc : P.DirectComplete)
    {accept gold : Diag seq R → Prop} {W₀ : Diag seq R}
    {i : B ⥤ (Scripts (P.Pres j)).Obj} [i.Full]
    (h : Flight j P p accept gold W₀) (d : Dock i good accept gold)
    (c : ScriptCone (P.Pres j) j) (W : (Scripts (P.Pres j)).Obj) (e : W.1 ≅ W₀) :
    Captures (C := (Scripts (P.Pres j)).triCat) P c.apex.h i p good W := by
  let S := P.Pres j
  let u := (inputs S).h
  have : u.Full := (base_ff S).1
  have : u.Faithful := (base_ff S).2
  intro n _ Y f
  choose Z ok iso using fun l => d.inwards (Y l)
  let r := fun l => (iso l).some
  obtain ⟨W',g,hg,side,K,k,hk,q⟩ := h n Z ok (fun l => e.inv ≫ u.map (f l) ≫ (r l).hom)
  have g' := (Over.iso e.hom).comp hg
  let X : (Scripts S).Obj := ⟨W',g'.pres dc W.2⟩
  obtain ⟨m,em⟩ := u.map_surjective (X := W) (Y := X) (e.hom ≫ g)
  refine ⟨X,m,Over.perform c (show Over j (u.map m) by rw [em]; exact g'),?_,?_⟩
  · intro l
    obtain ⟨y,s,a,b,t,h⟩ := side l
    have s' := (Over.iso (r l).hom).comp a
    obtain ⟨w,⟨v⟩⟩ := d.out b (s'.pres dc (i.obj (Y l)).2)
    obtain ⟨S',es⟩ := (i ⋙ u).map_surjective (X := Y l) (Y := w) (((r l).hom ≫ s) ≫ v.inv)
    change u.map (i.map S') = _ at es
    obtain ⟨T,et⟩ := u.map_surjective (X := X) (Y := i.obj w) (t ≫ v.inv)
    refine ⟨_,S',Over.perform c ?_,T,u.map_injective ?_⟩
    · change Over j (u.map _)
      rw [es]
      exact s'.comp (Over.iso _)
    exact (u.map_comp ..).trans ((congrArg₂ (· ≫ ·) rfl es).trans
      ((fork e (u.map (f l)) _ _ _ _ _ h).trans
        ((congrArg₂ (· ≫ ·) em et).symm.trans (u.map_comp ..).symm)))
  · obtain ⟨Z,w,⟨v⟩⟩ := d.best hk q.strong
    have q' : Predict P p ((j.post seq).h.map (v.hom ≫ k)) := by
      refine q.iso dc ((j.post seq).h.mapIso v.symm) (Iso.refl _) ?_
      intro
      rw [← atV_comp, ← atV_comp]
      simp only [Iso.refl_hom, Category.comp_id, Functor.mapIso_hom, Iso.symm_hom,
        ← Functor.map_comp, v.inv_hom_id_assoc]
    obtain ⟨_,t,u⟩ := Predict.apex_cut dc c (K := i.obj Z) (W := X) _ q'
    exact ⟨Z,_,w,t,u⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
