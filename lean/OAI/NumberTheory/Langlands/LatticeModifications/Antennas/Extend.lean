module

public import OAI.NumberTheory.Langlands.LatticeModifications.Part
public import OAI.NumberTheory.Langlands.DG.Graph.Rep.Span

/-! # Extending comparison isos from smaller seed sets -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open DG _root_.CategoryTheory

open Graph.Rep

variable {G H : Graph}
variable {C D : Type} [Category C] [Category D] [Preadditive C] [Preadditive D]
variable {X : G.Rep C} {u : Graph.Map H G}
variable {F F' : C ⥤ D} [F.Additive] [F'.Additive]

lemma naturality_span (p : X.post F ⟶ X.post F')
    {i j} {f : X.obj i ⟶ X.obj j} (h : X.Span f) :
    F.map f ≫ p.app j = p.app i ≫ F'.map f := by
  induction h with
  | edge e => exact p.naturality e
  | id => rw [F.map_id, F'.map_id, Category.id_comp, Category.comp_id]
  | zero => rw [F.map_zero, F'.map_zero, Limits.zero_comp, Limits.comp_zero]
  | add _ _ ih ik =>
    rw [F.map_add, F'.map_add, Preadditive.add_comp, Preadditive.comp_add, ih, ik]
  | neg _ ih =>
    rw [F.map_neg, F'.map_neg, Preadditive.neg_comp, Preadditive.comp_neg, ih]
  | comp _ _ ih ik =>
    rw [F.map_comp, F'.map_comp, Category.assoc, ik, ← Category.assoc, ih, Category.assoc]
  | inv e _ ih =>
    rw [← cancel_epi (F.map e.hom), ← Category.assoc,
      ← F.map_comp, e.hom_inv_id, F.map_id, Category.id_comp,
      ← Category.assoc, ih, Category.assoc,
      ← F'.map_comp, e.hom_inv_id, F'.map_id, Category.comp_id]

lemma compare_span (h : X.Resolves u)
    (p : (X.pre u).post F ≅ (X.pre u).post F') :
    ∃ q : X.post F ≅ X.post F', ∀ i, q.hom.app (u.obj i) = p.hom.app i := by
  choose r e w using h.cover
  let k i : F.obj (X.obj i) ≅ F'.obj (X.obj i) :=
    (F.mapIso (e i)).symm ≪≫ isoAt p (r i) ≪≫ F'.mapIso (e i)
  refine ⟨isoMk k ?_, ?_⟩
  · intro i j a
    change F.map (X.map a) ≫ (k j).hom = (k i).hom ≫ F'.map (X.map a)
    have n := naturality_span p.hom (h.full ((w i).comp ((Span.edge a).comp
      (Span.inv _ (w j)))))
    simp only [k, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, Functor.mapIso_hom]
    rw [← cancel_epi (F.map (e i).hom), ← Category.assoc, ← F.map_comp]
    rw [← Category.assoc, ← F.map_comp, Category.assoc (e i).hom,
      ← Category.assoc]
    rw [show (isoAt p (r j)).hom = p.hom.app _ from rfl, n, Category.assoc,
      ← F'.map_comp, Category.assoc, Category.assoc, (e j).inv_hom_id, Category.comp_id]
    rw [Category.assoc (F.map (e i).inv), ← Category.assoc (F.map (e i).hom), ← F.map_comp,
      (e i).hom_inv_id, F.map_id, Category.id_comp, F'.map_comp, ← Category.assoc]
    rfl
  · intro i
    have n := naturality_span p.hom (h.full (w (u.obj i)))
    change F.map (e _).inv ≫ p.hom.app _ ≫ F'.map (e (u.obj i)).hom = _
    rw [← n, ← Category.assoc, ← F.map_comp, Iso.inv_hom_id, F.map_id, Category.id_comp]

lemma extends_span (h : X.Resolves u) (w : Across.Extends X F F') :
    Across.Extends (X.pre u) F F' := by
  intro p
  obtain ⟨q,r⟩ := compare_span h p
  obtain ⟨j,s⟩ := w q
  exact ⟨j,fun i => (s _).trans (r i)⟩

section

variable {A B : DGCat.{0}} [Stable A] [Stable B]
variable {P : Price A.triCat} {X : G.Rep A.Obj}

/-- Arbitrary pairs are in a common negative-Ext-free region shown by prices. -/
def Short (y : G.Rep B.Obj) : Prop :=
  ∀ i j, ∃ Q : Price B.triCat, Q.Ioc (-1/4) (1/4) (y.obj i) ∧ Q.Ioc (-1/4) (1/4) (y.obj j)

/-- Comparisons extend after mapping out at a **single price**, assuming shortness. -/
def Cord (P : Price A.triCat) (X : G.Rep A.Obj) : Prop :=
  ∀ {B : DGCat.{0}} [Stable B] {Q : Price B.triCat} {F F' : A ⟶ B} {r r' : ℝ},
    Q.Complete → F.Shows P Q r → F'.Shows P Q r' → Short (X.post F.h) →
      Across.Extends X F.h F'.h

lemma Cord.small (h : Cord P X) (e : X.Resolves u) : Cord P (X.pre u) := by
  intro B _ Q F F' _ _ k f g s
  apply extends_span e
  apply h k f g
  intro i j
  obtain ⟨i',a,_⟩ := e.cover i
  obtain ⟨j',b,_⟩ := e.cover j
  obtain ⟨R,⟨x,y⟩,⟨z,w⟩⟩ := s i' j'
  exact ⟨R,⟨R.high_iso x (F.h.mapIso a),R.low_iso y (F.h.mapIso a)⟩,
    R.high_iso z (F.h.mapIso b),R.low_iso w (F.h.mapIso b)⟩

end
end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
