module

import Mathlib.Tactic.Choose
public import OAI.NumberTheory.Langlands.TFun.TIso

/-!
# Extend tensor functor data from a bijective-on-objects spine
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Lander
open scoped Ac

variable {C D E : Ac} [Tensor C] [Tensor D] [Tensor E]

def wmove (i : TFun C D) {X Y : C} (f : Mor (i X) (i Y)) (Z : C) :
    Mor (i (X ⊗ₒ Z)) (i (Y ⊗ₒ Z)) :=
  (i.mul X Z).inv ≫ₐ f ▷ₐ i Z ≫ₐ (i.mul Y Z).hom

/-- Maps on a spine, with a lift of arrows. -/
structure CableMap (i : TFun C D) (z : TFun C E) where
  mv {X Y} : Mor (i X) (i Y) → Mor (z X) (z Y)
  wire {X Y} (a : Mor X Y) : mv (i.map a) = z.map a
  seq {X Y Z} (f : Mor (i X) (i Y)) (g : Mor (i Y) (i Z)) :
    mv (f ≫ₐ g) = mv f ≫ₐ mv g
  add {X Y} (f g : Mor (i X) (i Y)) : mv (f+g) = mv f + mv g
  wr {X Y} (f : Mor (i X) (i Y)) (Z) :
    mv (wmove i f Z) = wmove z (mv f) Z

namespace CableMap
variable {i : TFun C D} {z : TFun C E}

lemma aid_move (s : CableMap i z) (X : C) :
    s.mv (aid (i X)) = aid _ := by
  rw [← i.map_aid, s.wire,z.map_aid]

end CableMap

lemma along_bij {α β : Type*} (q : β → Sort*) {f : α → β}
    (b : Function.Bijective f) (u : ∀ x, q (f x)) : ∃ v : ∀ y, q y, ∀ x, v (f x) = u x := by
  suffices ∀ y, ∃ z : q y, ∀ x, f x = y → HEq z (u x) by
    choose v e using this
    exact ⟨v,fun x => eq_of_heq (e _ x rfl)⟩
  rintro y
  obtain ⟨x,rfl⟩ := b.2 y
  exact ⟨u x,fun x' h => by rw [b.1 h]⟩

lemma along_bij₂ {α β : Type*} (q : β → β → Sort*) {f : α → β}
    (b : Function.Bijective f) (u : ∀ x y, q (f x) (f y)) :
    ∃ v : ∀ y z, q y z, ∀ x y, v (f x) (f y) = u x y := by
  choose w e using fun x => along_bij (q (f x)) b (u x)
  obtain ⟨v,d⟩ := along_bij (fun x => ∀ y, q x y) b w
  exact ⟨v,fun x y => by rw [d,e]⟩

namespace CableMap

private abbrev pack {i : TFun C D} (b : Function.Bijective i.obj)
    (o : D → E) (g : ∀ X Y, Mor X Y → Mor (o X) (o Y))
    (id : ∀ X, g _ _ (aid (i X)) = aid _)
    (seq : ∀ {X Y Z} (f : Mor (i X) (i Y)) (h : Mor (i Y) (i Z)),
      g _ _ (f ≫ₐ h) = g _ _ f ≫ₐ g _ _ h)
    (add : ∀ {X Y} (f h : Mor (i X) (i Y)),
      g _ _ (f+h) = g _ _ f + g _ _ h) : AF D E := {
    obj := o
    map := g _ _
    map_aid := by intro X; obtain ⟨_,rfl⟩ := b.2 X; apply id
    map_seq := by
      intro X Y Z
      obtain ⟨_,rfl⟩ := b.2 X
      obtain ⟨_,rfl⟩ := b.2 Y
      obtain ⟨_,rfl⟩ := b.2 Z
      exact seq
    map_add := by
      intro X Y
      obtain ⟨_,rfl⟩ := b.2 X
      obtain ⟨_,rfl⟩ := b.2 Y
      exact add }


/-- Extension on a bijective spine. The proof arranges by elimination
that the composite agrees *strictly* with `z`. Naturality needs
the cable `wr` law on all arrows; coherence diagrams can then all be
checked by cancellation on the spine. -/
theorem extend {i : TFun C D} {z : TFun C E} (s : CableMap i z)
    (b : Function.Bijective i.obj) :
    ∃ (F : TFun D E) (_ : i.seq F = z), ∀ {X Y} (f : Mor (i X) (i Y)),
      HEq (F.map f) (s.mv f) := by
  rcases z with ⟨⟨⟨y,a,_,_,_⟩,m,_,assoc,braid⟩,u,left,right⟩
  obtain ⟨o,e⟩ := along_bij (fun _ => E.Obj) b y
  replace e : y = fun X => o (i X) := (funext e).symm
  subst y
  have id := s.aid_move
  rcases s with ⟨h,wire,seq,add,wr⟩
  dsimp only [wmove] at id h wire seq add wr assoc braid m u left right
  obtain ⟨g,ge⟩ := along_bij₂ (fun X Y => Mor X Y → Mor (o X) (o Y)) b (@h)
  replace ge : @h = fun {_ _} f => g _ _ f := (funext fun X => funext fun Y => ge X Y).symm
  subst h
  change ∀ {X Y} (f h : Mor (i X) (i Y)), g _ _ (f+h) = g _ _ f + g _ _ h at add
  let L := pack b o g id seq add
  replace wire : @a = fun {_ _} f => L.map (i.map f) := by
    funext X Y f
    exact (wire f).symm
  subst a
  obtain ⟨t,me⟩ := along_bij₂ (fun X Y => IsoA (L X ⊗ₒ L Y) (L (X ⊗ₒ Y))) b
    (fun X Y => (m X Y).trans (L.iso (i.mul X Y)).symm)
  replace me : m = fun X Y => (t _ _).trans (L.iso (i.mul X Y)) := by
    funext X Y
    rw [me]
    apply IsoA.ext
    dsimp only [IsoA.trans,IsoA.symm]
    rw [Mor.seq_assoc,IsoA.inv_hom,Mor.seq_aid]
  subst m
  obtain ⟨v,ue⟩ : ∃ v, u = IsoA.trans v (L.iso i.unit) := by
    refine ⟨u.trans (L.iso i.unit).symm, ?_⟩
    apply IsoA.ext
    dsimp only [IsoA.trans,IsoA.symm]
    rw [Mor.seq_assoc,IsoA.inv_hom,Mor.seq_aid]
  subst u
  dsimp only [IsoA.trans, AF.iso] at assoc braid wr left right
  have br (X Y : D) :
      (t X Y).hom ≫ₐ L.map (tBraid ..).hom = (tBraid ..).hom ≫ₐ (t Y X).hom := by
    obtain ⟨X,rfl⟩ := b.2 X
    obtain ⟨Y,rfl⟩ := b.2 Y
    apply (L.iso (i.mul Y X)).hom_isIso.cancel_right.mp
    dsimp only [AF.iso]
    rw [Mor.seq_assoc, ← L.map_seq, ← i.braid, L.map_seq, ← Mor.seq_assoc,braid,Mor.seq_assoc]
  have ntR {X Y} (f : Mor X Y) (Z : D) :
      L.map f ▷ₐ L Z ≫ₐ (t Y Z).hom = (t X Z).hom ≫ₐ L.map (f ▷ₐ Z) := by
    obtain ⟨X,rfl⟩ := b.2 X
    obtain ⟨Y,rfl⟩ := b.2 Y
    obtain ⟨Z,rfl⟩ := b.2 Z
    apply ((L.iso (i.mul X Z)).inv_isIso.seq (t _ _).inv_isIso).cancel_left.mp
    apply (L.iso (i.mul Y Z)).hom_isIso.cancel_right.mp
    dsimp only [AF.iso]
    simp only [Mor.seq_assoc, IsoA.inv_hom_seq]
    rw [← L.map_seq, ← L.map_seq]
    simpa only [Mor.seq_assoc] using (wr f Z).symm
  have ntL (X : D) {Y Z} (f : Mor Y Z) :
      L X ◁ₐ L.map f ≫ₐ (t X Z).hom = (t X Y).hom ≫ₐ L.map (X ◁ₐ f) := by
    apply (L.iso (tBraid ..)).hom_isIso.cancel_right.mp
    dsimp only [AF.iso]
    rw [Mor.seq_assoc,br,raₐ% tBraid_nat,ntR]
    rw [Mor.seq_assoc (t ..).hom, ← L.map_seq,tBraid_nat,L.map_seq, ← Mor.seq_assoc (t ..).hom,
      br,Mor.seq_assoc]
  have natural {X X' Y Y'} (f : Mor X X') (h : Mor Y Y') :
      L.map f ⊗ₐ L.map h ≫ₐ (t _ _).hom = (t _ _).hom ≫ₐ L.map (f ⊗ₐ h) := by
    have split : ∀ {A B C D' : D} (f : Mor A B) (h : Mor C D'),
        f ⊗ₐ h = (f ▷ₐ C ≫ₐ B ◁ₐ h) := fun f h => by rw [← tMap_seq,Mor.seq_aid,Mor.aid_seq]
    rw [split, L.map_seq, ← Mor.seq_assoc, ← ntR, Mor.seq_assoc, ← ntL, ← Mor.seq_assoc,
      ← tMap_seq,Mor.seq_aid,Mor.aid_seq]
  have asq (X Y Z : D) :
      (t X Y).hom ▷ₐ L Z ≫ₐ (t _ _).hom ≫ₐ L.map (tAssoc ..).hom =
      (tAssoc ..).hom ≫ₐ L X ◁ₐ (t Y Z).hom ≫ₐ (t _ _).hom := by
    obtain ⟨X,rfl⟩ := b.2 X
    obtain ⟨Y,rfl⟩ := b.2 Y
    obtain ⟨Z,rfl⟩ := b.2 Z
    specialize assoc X Y Z
    simp only [wr_seq, wl_seq, Mor.seq_assoc] at assoc
    rw [raₐ% ntR, raₐ% ntL] at assoc
    simp only [← L.map_seq] at assoc
    rw [i.assoc,L.map_seq] at assoc
    apply (L.map_isIso _).cancel_right.mp
    simpa only [Mor.seq_assoc] using assoc
    exact ((IsoA.tensor (.refl _) (i.mul Y Z)).hom_isIso).seq (i.mul ..).hom_isIso
  let F : TFun D E := {
    toAF := L
    mul := t
    mul_nat := natural
    assoc := asq
    braid := br
    unit := v
    lunit := by
      intro X
      obtain ⟨X,rfl⟩ := b.2 X
      specialize left X
      rw [wr_seq, Mor.seq_assoc,Mor.seq_assoc,raₐ% ntR] at left
      simpa only [← L.map_seq,i.lunit] using left
    runit := by
      intro X
      obtain ⟨X,rfl⟩ := b.2 X
      specialize right X
      rw [wl_seq,Mor.seq_assoc,Mor.seq_assoc,raₐ% ntL] at right
      simpa only [← L.map_seq,i.runit] using right }
  -- structural fields of z now definitionally agree (proof irrelevance)
  exact ⟨F,rfl,fun _ => HEq.rfl⟩

end CableMap
end Lander
end OAI.NumberTheory.Langlands.LatticeModifications
