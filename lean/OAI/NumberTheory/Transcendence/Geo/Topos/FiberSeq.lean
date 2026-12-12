module

public import OAI.NumberTheory.Transcendence.Geo.Topos.Fiber
public import OAI.NumberTheory.Transcendence.Geo.Cx.Cart

/-!
# Fiber sequences of complexes of sheaves
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

lemma Cx.isCart_iff_of_cube_cart
    {A : Cx} {B : Cx} {C : Cx} {D : Cx}
    {A' : Cx} {B' : Cx} {C' : Cx} {D' : Cx}
    {t : A ⟶ₖ B} {l : A ⟶ₖ C} {r : B ⟶ₖ D} {b : C ⟶ₖ D}
    {t' : A' ⟶ₖ B'} {l' : A' ⟶ₖ C'} {r' : B' ⟶ₖ D'} {b' : C' ⟶ₖ D'}
    {α : A ⟶ₖ A'} {β : B ⟶ₖ B'} {γ : C ⟶ₖ C'} {ε : D ⟶ₖ D'}
    (T : IsCart t α β t') (L : γ.comp l = l'.comp α)
    (R : ε.comp r = r'.comp β) (S : IsCart b γ ε b')
    (w : r.comp t = b.comp l) (w' : r'.comp t' = b'.comp l') :
    IsCart t l r b ↔ IsCart t' l' r' b' := by
  constructor
  · intro h
    refine IsCart.cancel_top ?_ T w'
    rw [← L, ← R]
    exact h.paste_vert S
  · intro h
    refine IsCart.cancel_bottom ?_ S w
    rw [L, R]
    exact T.paste_vert h

namespace CxSh

variable {S : Site} {A : CxSh S} {B : CxSh S} {C : CxSh S} {D : CxSh S}
variable {t : A.Hom B} {l : A.Hom C} {r : B.Hom D} {b : C.Hom D}

@[implicit_reducible] def shift (A : CxSh S) (n : ℤ) : CxSh S where
  stalk p := (A.stalk p).shift n
  sheets i := A.sheets (i+n)
  additive i := A.additive (i+n)
  d_map {i j} _ _ _ hs := (A.d_map (show i+n+1=j+n by omega) hs).zsmul (Cx.sign n)

def Hom.shift (f : A.Hom B) (n : ℤ) : (A.shift n).Hom (B.shift n) where
  app p := (f.app p).shift n
  map i := f.map (i+n)

namespace fiber

def ι (t : A.Hom B) : (B.shift (-1)).Hom (fiber t) where
  app p := Cx.fiber.ι (t.app p)
  map i _ _ hs := ⟨Sheets.good_zero _ _, B.map_reindex (show i+ -1=i-1 by omega) hs⟩

lemma shortExact (t : A.Hom B) : ShortExact (ι t) (π t) :=
  fun p => Cx.fiber.shortExact (t.app p)

lemma π_map (l : A.Hom C) (r : B.Hom D) (w : b.comp l = r.comp t) :
    (π b).comp (map l r w) = l.comp (π t) := rfl

lemma map_ι (l : A.Hom C) (r : B.Hom D) (w : b.comp l = r.comp t) :
    (map l r w).comp (ι t) = (ι b).comp (r.shift _) :=
  Hom.ext fun p => Cx.fiber.map_ι _ _ (sq_stalk w p)

abbrev zeroPath (B : CxSh S) : CxSh S := fiber (.id B)

/-- The map from the fiber of `t` to the zero-path complex of `B`. -/
def toPath (t : A.Hom B) : (fiber t).Hom (zeroPath B) := map t (.id B) rfl

def pathMap (r : B.Hom D) : (zeroPath B).Hom (zeroPath D) := map r r rfl

lemma π_toPath (t : A.Hom B) : (π _).comp (toPath t) = t.comp (π t) := rfl

lemma π_pathMap (r : B.Hom D) : (π _).comp (pathMap r) = r.comp (π _) := rfl

lemma toPath_ι (t : A.Hom B) : (toPath t).comp (ι t) = ι _ := map_ι t (.id B) rfl

lemma toPath_map (l : A.Hom C) (r : B.Hom D) (w : b.comp l = r.comp t) :
    (toPath b).comp (map l r w) = (pathMap r).comp (toPath t) := by
  refine Hom.ext fun p => Cx.Hom.ext fun i x => Cx.fiber.ext ?_ rfl
  exact congrArg (fun u => (u.app p).f i (Cx.fiber.fst x)) w

lemma acyclic_zeroPath (B : CxSh S) (p) : ((zeroPath B).stalk p).Acyclic :=
  Cx.fiber.acyclic_iff.mpr Cx.Hom.qiso_id

lemma qiso_pathMap (r : B.Hom D) : (pathMap r).Qiso := by
  intro p i
  have := acyclic_zeroPath B p i
  have := acyclic_zeroPath D p i
  exact ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0,Subsingleton.elim ..⟩⟩

end fiber

def IsCart (t : A.Hom B) (l : A.Hom C) (r : B.Hom D) (b : C.Hom D) : Prop :=
  ∀ p, Cx.IsCart (t.app p) (l.app p) (r.app p) (b.app p)

namespace IsCart

lemma comm (s : IsCart t l r b) : r.comp t = b.comp l :=
  Hom.ext fun p => (s p).comm

lemma qiso (s : IsCart t l r b) : (fiber.map l r s.comm.symm).Qiso :=
  fun p => (s p).qiso

lemma flip (s : IsCart t l r b) : IsCart l t b r :=
  fun p => (s p).flip

lemma of_vert (sq : r.comp t = b.comp l) (hl : l.Qiso) (hr : r.Qiso) : IsCart t l r b :=
  fun p => .of_vert (fiber.sq_stalk sq p) (hl p) (hr p)

lemma of_horiz (sq : r.comp t = b.comp l) (ht : t.Qiso) (hb : b.Qiso) : IsCart t l r b :=
  (of_vert sq.symm ht hb).flip

lemma horiz_iff (s : IsCart t l r b) : t.Qiso ↔ b.Qiso :=
  forall_congr' fun p => (s p).horiz_iff

lemma vert_iff (s : IsCart t l r b) : l.Qiso ↔ r.Qiso := s.flip.horiz_iff

end IsCart

lemma isCart_iff (w : r.comp t = b.comp l) : IsCart t l r b ↔ (fiber.map l r w.symm).Qiso :=
  ⟨IsCart.qiso, fun h p => ⟨fiber.sq_stalk w p,h p⟩⟩

lemma fiber.isCart_section_iff (w : r.comp t = b.comp l) (U : Sh S) :
    Cx.IsCart (t.onSection U) (l.onSection U) (r.onSection U) (b.onSection U) ↔
      ((map l r w.symm).onSection U).Qiso :=
  (qiso_map_section_iff l r w.symm U).trans
    ⟨fun h => ⟨sq_section w U, h⟩, fun h => h.qiso⟩ |>.symm

end CxSh
end OAI.NumberTheory.Transcendence
