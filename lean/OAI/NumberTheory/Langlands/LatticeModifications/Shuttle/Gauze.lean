module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Dials
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Pane.Corona

/-!
# Partial readings and Kan extension above the incidence line
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory DG


open Functor Probe SubLine Pane

variable {C I D : Type} [Category.{0} C] [Category.{0} I] [Category.{0} D]

/-- Partial panel comparison on the good pairs. -/
structure Gauze (good : C → I → Prop) (X Y : C ⥤ I ⥤ D) where
  atPair (a x) (h : good a x) : (X.obj a).obj x ≅ (Y.obj a).obj x
  row {a x y} (p : good a x) (q : good a y) (f : x ⟶ y) :
    (X.obj a).map f ≫ (atPair a y q).hom = (atPair a x p).hom ≫ (Y.obj a).map f
  col {a b x} (p : good a x) (q : good b x) (f : a ⟶ b) :
    (X.map f).app x ≫ (atPair b x q).hom = (atPair a x p).hom ≫ (Y.map f).app x

namespace Gauze

variable {ι : Type} {s t : Set (ι → ℚ)} {d : ι → ℕ}
variable {A R : DGCat.{0}} [Stable A] {P : A.Obj → Prop} (l : Lens P (𝟭 A.Obj))

-- For elaboration performance at definitional equalities through stacked diagrams.
set_option backward.isDefEq.lazyProjDelta false


variable [Finite ι] [TipAPI.{0}]

include l

private abbrev inspect (d : ι → ℕ) (h : s ⊆ t) (A : DGCat.{0}) :=
  dial d t A ⋙ (whiskeringLeft ..).obj (widen d h)

private lemma transparent (m : Summit s t) (h : s ⊆ t)
    (X Y : (SubLine.cat d t A).Obj) (g : Global Y)
    (p : ∀ x, P (((inspect d h A).obj X).obj x)) (q : ∀ x, P (((inspect d h A).obj Y).obj x)) :
    Function.Bijective ((inspect d h A).map (X := X) (Y := Y)) ∧
      (SubLine.cat d t A).NoNeg X Y := by
  have k : Lens (fun f => ∀ x, P (f.obj x)) (dial d s A) := l.dialed d s
  rw [inspect, ← dial_trim] at p q ⊢
  exact ⟨(k.bij p q).comp (m.bijective h X g), m.noNeg h g (k.neg p q)⟩

variable {good : C → SubLine d t → Prop}
variable {X Y : C ⥤ (SubLine.cat d t A).Obj}
variable (v : Gauze good (X ⋙ dial d t A) (Y ⋙ dial d t A))
variable (g : ∀ a, Global (Y.obj a))
variable (p : ∀ a x, good a x → P (((dial d t A).obj (X.obj a)).obj x))
variable (m : Summit s t) (h : s ⊆ t) (k : ∀ a x, x.level ∈ s → good a x)

include v g p m h k

lemma lift :
    (∀ a b, (SubLine.cat d t A).NoNeg (X.obj a) (Y.obj b)) ∧
    ∃ u : X ⟶ Y, ∀ a x, good a x → IsIso ((dial d t A).map (u.app a) |>.app x) := by
  have q (a x) (w : good a x) := l.stays (v.atPair a x w) (p a x w)
  have b (a b) := transparent l m h (X.obj a) _ (g b)
    (fun x => p _ _ (k _ _ x.2)) (fun x => q _ _ (k _ _ x.2))
  have make (a) : ∃ u : X.obj a ⟶ Y.obj a, ∀ x w,
      ((dial d t A).map u).app x = (v.atPair a x w).hom := by
    let r := {x | ∃ y : SubLine d t, y.level = x ∧ good a y}
    have i : r ⊆ t := by rintro _ ⟨y,rfl,_⟩; exact y.2
    have j : s ⊆ r := fun x hx => ⟨.mk _ x (h hx),rfl,k _ _ hx⟩
    have m' : Summit r t := by
      obtain ⟨x,y,z,w,e⟩ := m; exact ⟨x,y,z,w.trans j,e⟩
    have top (x : SubLine d r) : good a ((widen d i).obj x) := by
      rcases x with ⟨⟨⟨x⟩⟩,⟨y,e,z⟩⟩
      change y.level = x at e
      subst x; exact z
    obtain ⟨u,e⟩ := (transparent l m' i (X.obj a) _ (g a)
      (fun x => p _ _ (top x)) (fun x => q _ _ (top x))).1.2
        ⟨fun x => (v.atPair _ _ (top x)).hom, fun x y f =>
          v.row (top x) (top y) ((widen d i).map f)⟩
    exact ⟨u,fun x w => NatTrans.congr_app e ⟨x.val,x,rfl,w⟩⟩
  choose u e using make
  have nat {a c} (f : a ⟶ c) : X.map f ≫ u c = u a ≫ Y.map f := by
    apply (b a c).1.1
    ext x
    let y := (widen d h).obj x
    change ((dial d t A).map _).app y = ((dial d t A).map _).app y
    rw [map_comp,map_comp,NatTrans.comp_app,NatTrans.comp_app,
      e _ y (k _ _ x.2), e _ y (k _ _ x.2)]
    exact v.col _ _ f
  exact ⟨fun _ _ => (b _ _).2, ⟨u, @nat⟩, fun a x w =>
    show IsIso (((dial d t A).map (u a)).app x) from by rw [e a x w]; infer_instance⟩

end Gauze
end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
