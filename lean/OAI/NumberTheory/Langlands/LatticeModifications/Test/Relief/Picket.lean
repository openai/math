module
import OAI.NumberTheory.Langlands.DG.Pointwise
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Push
public import OAI.NumberTheory.Langlands.DG.LinTrans
public import OAI.NumberTheory.Langlands.DG.Pre

/-!
# Lifting relief calculus on raw packet representations
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Test
open _root_.CategoryTheory DG Collapse

variable {ι κ : Type} {S : Test ι} {T : Test κ} {C : DGCat.{0}}

-- Avoid unnecessary reductions through enhancements.
set_option backward.isDefEq.lazyProjDelta false

namespace Relief

section
variable {A : Type} [Category A] {a b x y : A}

lemma iso_of_align {f : a ⟶ b} {g : x ⟶ y} (e : Aligned f g) (h : IsIso g) : IsIso f := by
  cases e
  exact h

end

abbrev Rep (S : Test ι) (C : DGCat.{0}) := lin S.Packet ⇉ C

variable (C)

/-- The marked endofunctor on raw packet representations. -/
def raw (m : S.Push) : Mark (Rep S C) where
  T := (m.move.lin.pre C).enh
  s :=
    eqToHom (by rw [lin.map_id, Strict.id_enh, DGCat.Obj.eta_pre, Strict.id_enh]) ≫
      pre2 C (lin.map2 m.s)

variable {C} {x y z : (Rep S C).Obj}
  {F G H : S.Packet ⥤ S.Packet} [F.Additive] [G.Additive] [H.Additive]

/-- Formula for a vertical map, allowing object renames. -/
def Lifts (X : (Rep S C).Obj) (α : F ⟶ G) (f : x ⟶ y) :=
  Aligned f (postMap X (lin.map2 α))

variable {X : (Rep S C).Obj} {α : F ⟶ G} {β : G ⟶ H} {f : x ⟶ y} {g : y ⟶ z}

lemma Lifts.unique (h : Lifts X α f) {g : x ⟶ y} (k : Lifts X α g) : f = g :=
  (h.trans k.symm).eq

lemma Lifts.comp (h : Lifts X α f) (k : Lifts X β g) :
    Lifts X (α ≫ β) (f ≫ g) := by
  rw [Lifts, lin.map2_comp, postMap_comp]
  exact Aligned.comp h k

lemma lift_iso (X : (Rep S C).Obj) (i : F ≅ G)
    (a : x = X.comp (lin.map F).enh) (b : y = X.comp (lin.map G).enh) :
    ∃ j : x ≅ y, Lifts X i.hom j.hom := by
  subst x y
  exact ⟨asIso (postMap X (lin.map2 i.hom)), Aligned.refl⟩

lemma toe {A : DGCat.{0}} {F G : Enh A A} (e : A.eta = F) (f : F ⟶ G) (x : A.Obj) :
    Aligned (atV (eqToHom e ≫ f) x) (atV f x) := by
  cases e
  rw [eqToHom_refl, Category.id_comp]
  exact .refl

lemma pre_toe {A : DGCat.{0}} {F G : Enh A A}
    (e : (A ⇉ C).eta = (F.pre C).enh)
    (f : F ⟶ G) (x : Enh A C) :
    Aligned (atV (eqToHom e ≫ pre2 C f) x) (postMap x f) :=
  (toe e _ _).trans (.of_eq (atV_pre2 ..))

lemma lifts_arrow (m : S.Push) (X : (Rep S C).Obj) :
    Lifts X m.s ((raw C m).arrow X) := by
  simp only [Mark.arrow, raw, Lifts]
  exact pre_toe ..

lemma lifts_arrow_after (m n : S.Push) (X : (Rep S C).Obj) :
    Lifts X (Functor.whiskerRight m.s n.move.f) ((raw C m).arrow ((raw C n).obj X)) := by
  have k := lifts_arrow m (X.comp n.move.lin)
  exact k.trans ((postMap_postMap _ _ _).trans
    ((lin.map2_right m.s n.move.f).post X).symm)

lemma as_pre {A B C : DGCat.{0}} (x : Enh A B) {F G : Enh B C} (f : F ⟶ G) :
    Aligned ((x.pre C).enh.h.map f) (preMap x f) :=
  (Aligned.of_eq ((x.pre C).enh_h_map f)).trans (preMap_aligned x f).symm

lemma lifts_map_arrow (m n : S.Push) (X : (Rep S C).Obj) :
    Lifts X (Functor.whiskerLeft n.move.f m.s)
      ((raw C n).h.map ((raw C m).arrow X)) := by
  have l : Aligned ((raw C n).h.map ((raw C m).arrow X))
      (preMap n.move.lin ((raw C m).arrow X)) :=
    as_pre n.move.lin _
  exact l.trans <| ((lifts_arrow m X).pre n.move.lin).trans <|
    (preMap_postMap ..).trans ((lin.map2_left n.move.f m.s).post X).symm

lemma twice (m n : S.Push) (X : (Rep S C).Obj) :
    (raw C n).obj ((raw C m).obj X) = X.comp (lin.map (n.move.f ⋙ m.move.f)).enh := by
  rw [lin.map_enh_comp, ← DGCat.Obj.comp_assoc]
  rfl

theorem raw_law {D : Type} [AddCommMonoid D] {M : D → S.Push}
    (h : Push.Law M) (C : DGCat.{0}) :
    Mark.Law (fun d => raw C (M d)) where
  zero X := by
    have := h.zero
    exact iso_of_align (lifts_arrow (M 0) X) (by infer_instance)
  add d e X := by
    obtain ⟨i, hi⟩ := h.add d e
    obtain ⟨j, hj⟩ := lift_iso X i rfl (twice (M d) (M e) X)
    refine ⟨j, ?_⟩
    have p := (lifts_arrow (M (d+e)) X).comp hj
    have s : (M (d+e)).s ≫ i.hom =
        (M d).s ≫ Functor.whiskerRight (M e).s (M d).move.f :=
      NatTrans.ext (funext hi)
    rw [s] at p
    exact p.unique ((lifts_arrow _ _).comp (lifts_arrow_after _ _ _))
  comm d e X := by
    obtain ⟨i, hi⟩ := h.comm d e
    obtain ⟨j, hj⟩ := lift_iso X i (twice (M d) (M e) X) (twice (M e) (M d) X)
    refine ⟨j, ?_⟩
    have p := (lifts_map_arrow (M d) (M e) X).comp hj
    have s : Functor.whiskerLeft (M e).move.f (M d).s ≫ i.hom =
        Functor.whiskerRight (M d).s (M e).move.f :=
      NatTrans.ext (funext hi)
    rw [s] at p
    exact p.unique (lifts_arrow_after (M d) (M e) X)
  self d X := by
    have s : Functor.whiskerLeft (M d).move.f (M d).s =
        Functor.whiskerRight (M d).s (M d).move.f :=
      NatTrans.ext (funext (h.self d))
    have p := lifts_map_arrow (M d) (M d) X
    rw [s] at p
    exact (lifts_arrow_after (M d) (M d) X).unique p

lemma zero_of_align {A : Type} [Category A] [Limits.HasZeroMorphisms A] {a b x y : A}
    {f : a ⟶ b} {g : x ⟶ y} (e : Aligned f g) (h : g = 0) : f = 0 := by
  cases e
  exact h

lemma killed {A : Type} [Category A] [Limits.HasZeroMorphisms A] {x y z : A}
    {g : y ⟶ z} (u : IsIso g) {f : x ⟶ y} (h : f ≫ g = 0) : f = 0 :=
  (cancel_mono g).mp (h.trans (Limits.zero_comp ..).symm)

lemma undo (m : S.Push) (η : m.move.f ⟶ 𝟭 S.Packet) (X : (Rep S C).Obj)
    (u : ∀ t, IsIso (X.h.map ((lin.ι _).map (η.app t)))) :
    Nonempty ((raw C m).obj X ≅ X) ∧
    ((∀ t, m.s.app t ≫ η.app t = 0) → (raw C m).arrow X = 0) := by
  have : IsIso (postMap X (lin.map2 η)) := by
    apply isIso_of_atV
    intro a
    erw [atV_postMap, lin.atV_map2]
    exact u a
  change Nonempty (X.comp m.move.lin ≅ X) ∧ _
  refine ⟨⟨asIso (postMap X (lin.map2 η)) ≪≫ eqToIso ?_⟩, fun h => ?_⟩
  · rw [lin.map_id, Strict.id_enh, DGCat.Obj.comp_eta]
  · apply zero_of_align (lifts_arrow m X)
    apply killed this
    rw [← postMap_comp, ← lin.map2_comp]
    rw [show m.s ≫ η = 0 from NatTrans.ext (funext h), lin.map2_zero]
    exact zero_of_align (postMap_aligned ..) (Functor.map_zero ..)

end Relief
end OAI.NumberTheory.Langlands.LatticeModifications.Test
