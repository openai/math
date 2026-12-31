module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Gear
public import OAI.NumberTheory.Langlands.DG.Whisk

/-!
# Gear calculus for Iceblink

Liftability of a natural iso through fixed chosen enhancements of both
functors. Characterize by checking the components of an enhanced iso,
and deduce compatibility with both kinds of whiskering and associativity.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Gear.Calculus

open DG _root_.CategoryTheory

variable {A B C D : DGCat.{0}} {f g h : Gear A B}

theorem code : f.code = g.code ↔ ∃ i, f.Gel g i := by
  constructor
  · intro e
    exact ⟨_, DMap.isoOfEq e, rfl⟩
  · rintro ⟨_,j,-⟩
    exact DMap.mk_eq.mpr ⟨j⟩

theorem gel_iff {i} : f.Gel g i ↔ ∃ j : f.enh ≅ g.enh,
    ∀ X : A.Obj, Aligned (atV j.hom X) (i.hom.app X) := by
  obtain ⟨f,_,rfl⟩ := f
  obtain ⟨g,_,rfl⟩ := g
  apply exists_congr
  intro j
  change (Iso.refl _ ≪≫ isoH j ≪≫ Iso.refl _) = i ↔ _
  rw [Iso.refl_trans, Iso.trans_refl]
  constructor
  · rintro rfl X; exact .refl
  · intro h
    exact Iso.ext (NatTrans.ext (funext (fun X => (h X).eq)))

theorem symm {i} (p : f.Gel g i) : g.Gel f i.symm := by
  obtain ⟨j,rfl⟩ := p
  refine ⟨j.symm, ?_⟩
  exact Iso.ext (Category.assoc (eqToHom g.agrees.symm) (isoH j).inv
    (eqToHom f.agrees)).symm

theorem trans {i j} (p : f.Gel g i) (q : g.Gel h j) : f.Gel h (i ≪≫ j) := by
  obtain ⟨a,p⟩ := gel_iff.mp p
  obtain ⟨b,q⟩ := gel_iff.mp q
  refine gel_iff.mpr ⟨a ≪≫ b, fun X => ?_⟩
  exact (Aligned.of_eq (atV_comp a.hom b.hom X)).trans ((p X).comp (q X))

theorem frozen (e : f.enh = g.enh) (q : f.h = g.h) :
    f.Gel g (eqToIso q) := by
  have : f = g := by cases f; cases g; cases e; cases q; rfl
  subst g
  refine gel_iff.mpr ⟨.refl _, fun X => ?_⟩
  exact (Aligned.of_eq (atV_id f.enh X)).trans
    (.id (congrArg (fun F => F.obj X) f.agrees))

theorem assoc (f : Gear A B) (g : Gear B C) (h : Gear C D) :
    ((f.seq g).seq h).Gel (f.seq (g.seq h)) (.refl _) :=
  frozen (f := (f.seq g).seq h) (g := f.seq (g.seq h))
    (h.enh.comp_assoc g.enh f.enh).symm rfl

theorem post {i} (p : f.Gel g i) (k : Gear B C) :
    (f.seq k).Gel (g.seq k) (Functor.isoWhiskerRight i k.h) := by
  obtain ⟨j,p⟩ := gel_iff.mp p
  refine gel_iff.mpr ⟨asIso (postMap k.enh j.hom), fun X => ?_⟩
  exact (Aligned.of_eq (atV_postMap k.enh j.hom X)).trans <|
    ((p X).map k.enh.h).trans (.map_eq k.agrees _)

theorem pre {i} (p : f.Gel g i) (k : Gear C A) :
    (k.seq f).Gel (k.seq g) (Functor.isoWhiskerLeft k.h i) := by
  obtain ⟨k,_,rfl⟩ := k
  obtain ⟨j,p⟩ := gel_iff.mp p
  refine gel_iff.mpr ⟨asIso (preMap k j.hom), fun X => ?_⟩
  exact (Aligned.of_eq (atV_preMap k j.hom X)).trans (p _)

theorem hComp (F : A ⟶ B) (G : B ⟶ C) :
    (ofMap (F ≫ G)).Gel ((ofMap F).seq (ofMap G)) (DMap.hComp F G) :=
  ⟨DMap.repComp F G, Iso.refl_trans _⟩

theorem hArr (F : Strict A B) : (ofMap F.arr).Gel (ofStrict F) F.hArr :=
  ⟨DMap.mkRepIso F.enh, Iso.refl_trans _⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Gear.Calculus
