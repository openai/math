module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark.MarkTrace
public import OAI.NumberTheory.Langlands.BUP.UltraHom

/-!
# Additivity of traced marks
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark
open CategoryTheory DG _root_.Filter

section

variable {C : DGCat.{0}}

private def EqArr {x y z : C.Obj} (f : x ⟶ y) (g : x ⟶ z) : Prop :=
  ∃ i : y ≅ z, f ≫ i.hom = g

private theorem EqArr.symm {x y z : C.Obj} {f : x ⟶ y} {g : x ⟶ z} :
    EqArr f g → EqArr g f := by
  rintro ⟨i,rfl⟩
  exact ⟨i.symm,by simp⟩

private theorem EqArr.trans {x y z w : C.Obj} {f : x ⟶ y} {g : x ⟶ z} {h : x ⟶ w} :
    EqArr f g → EqArr g h → EqArr f h := by
  rintro ⟨i,rfl⟩ ⟨j,rfl⟩
  exact ⟨i ≪≫ j,by simp⟩

private theorem EqArr.tail {x y z : C.Obj} (p q : Mark C)
    {f : x ⟶ y} {g : y ⟶ z} :
    EqArr f (p.arrow x) → EqArr g (q.arrow y) →
    EqArr (f ≫ g) (p.arrow x ≫ q.arrow _) := by
  rintro ⟨i,a⟩ ⟨j,b⟩
  refine ⟨j ≪≫ q.h.mapIso i,?_⟩
  change (f ≫ g) ≫ j.hom ≫ q.h.map i.hom = _
  rw [Category.assoc,← Category.assoc g,b,← q.naturality,← Category.assoc,a]

private theorem EqArr.add_iso {x y : C.Obj} (p q r : Mark C) (i : x ≅ y) :
    EqArr (r.arrow x) (p.arrow x ≫ q.arrow _) →
    EqArr (r.arrow y) (p.arrow y ≫ q.arrow _) := by
  rintro ⟨j,e⟩
  refine ⟨r.h.mapIso i.symm ≪≫ j ≪≫ q.h.mapIso (p.h.mapIso i),?_⟩
  change _ ≫ r.h.map i.inv ≫ j.hom ≫ q.h.map (p.h.map i.hom) = _
  rw [← r.naturality_assoc,← Category.assoc _ j.hom,e,Category.assoc,
    ← q.naturality,← p.naturality_assoc,i.inv_hom_id_assoc]

@[expose] public def Adds {E : Type} [AddCommMonoid E] (m : E → Mark C) : Prop :=
  ∀ d e x, ∃ i : (m (d+e)).obj x ≅ (m e).obj ((m d).obj x),
    (m (d+e)).arrow x ≫ i.hom = (m d).arrow x ≫ (m e).arrow ((m d).obj x)

end

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)] {K : BUP U C}
  (s : K.EventuallyExact (D := K.cat.triCat) K.q.h)

include s in
private theorem EqArr.assemble {x y z : K.pre.Obj} (f : x ⟶ y) (g : x ⟶ z)
    (h : ∀ᶠ i in U.f, EqArr ((K.eval i).h.map f) ((K.eval i).h.map g)) :
    EqArr (K.q.h.map f) (K.q.h.map g) := by
  obtain ⟨k,l⟩ := K.assemble_hom (X := y) (Y := z)
    (p := fun i k => IsIso k ∧ (K.eval i).h.map f ≫ k = (K.eval i).h.map g)
    (h.mono fun i ⟨a,b⟩ => ⟨a.hom,(inferInstanceAs (IsIso a.hom)),b⟩)
  have := s.map_isIso (f := k) (l.mono fun _ t => t.1)
  refine ⟨asIso (K.q.h.map k), ?_⟩
  rw [asIso_hom,← K.q.h.map_comp]
  exact s.map_eq (l.mono fun _ t => (Functor.map_comp ..).trans t.2)

include s in
public theorem Trace.adds (v : K.Valid) {E : Type} [AddCommMonoid E]
    {n : ∀ i, E → Mark (C i)} {m : E → Mark K.cat}
    (r : ∀ d, Trace K (fun i => n i d) (m d))
    (t : ∀ᶠ i in U.f, Adds (n i)) : Adds m := by
  intro d e X
  obtain ⟨x,⟨i⟩⟩ := v.exists_rep X
  apply EqArr.add_iso (m d) (m e) _ i
  obtain ⟨y,f,a,h⟩ := r d x
  obtain ⟨z,g,b,j⟩ := r e y
  obtain ⟨w,p,c,k⟩ := r (d+e) x
  refine (EqArr.symm c).trans (EqArr.trans ?_ (EqArr.tail _ _ a b))
  rw [← K.q.h.map_comp]
  apply EqArr.assemble s
  filter_upwards [t,h,j,k] with i add A B C
  rw [Functor.map_comp]
  exact EqArr.trans C (EqArr.trans (add d e _) (EqArr.tail _ _ A B).symm)

end OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark
