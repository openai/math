module

public import OAI.NumberTheory.Transcendence.Geo.Topos.AssocPairing

/-!
# Direct image pairing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Cx.Pairing.Maps

variable {X : Cx} {Y : Cx} {Z : Cx} {X' : Cx} {Y' : Cx} {Z' : Cx}
variable {P : Pairing X Y Z} {P' : Pairing X' Y' Z'} {a : X ⟶ₖ X'} {b : Y ⟶ₖ Y'} {c : Z ⟶ₖ Z'}

lemma reflect {A : Cx} {B : Cx} {C : Cx} {Q : Pairing A B C}
    (m : P.Maps P' a b c) (hc : ∀ i, Function.Injective (c.f i))
    {f : A ⟶ₖ X} {g : B ⟶ₖ Y} {h : C ⟶ₖ Z}
    (n : Q.Maps P' (a.comp f) (b.comp g) (c.comp h)) :
    Q.Maps P f g h :=
  fun _ _ k e x y => hc k ((n e x y).trans (m e _ _).symm)

lemma reflect_assoc {A : Cx} {B : Cx} {C : Cx} {A' : Cx} {B' : Cx} {C' : Cx}
    {Q : Pairing Z A C} {Q' : Pairing Z' A' C'}
    {R : Pairing Y A B} {R' : Pairing Y' A' B'}
    {S : Pairing X B C} {S' : Pairing X' B' C'}
    (m : P.Maps P' a b c) {f g h} (n : Q.Maps Q' c f h) (r : R.Maps R' b f g)
    (s : S.Maps S' a g h) (hh : ∀ i, Function.Injective (h.f i))
    (w : P'.Assoc Q' R' S') : P.Assoc Q R S := by
  intro _ _ _ _ _ _ e₁ e₂ e₃ x y z
  apply hh
  rw [n, m, s, r]
  exact w e₁ e₂ e₃ _ _ _

lemma reflect_dga {P : Pairing X X X} {P' : Pairing X' X' X'}
    (m : P.Maps P' a a a) (ha : ∀ i, Function.Injective (a.f i))
    {e} (w : P'.DGA (a.f 0 e)) : P.DGA e where
  assoc := m.reflect_assoc m m m ha w.assoc
  cycle_one := by apply ha; rw [← Hom.comm, map_zero]; exact w.cycle_one
  one_mul _ := by apply ha; rw [m, w.one_mul]
  mul_one _ := by apply ha; rw [m, w.mul_one]

variable {K : Type*} [Ring K] [Z.Scalar K] [Z'.Scalar K]

lemma reflect_leftLinear [X.Scalar K] [X'.Scalar K]
    (m : P.Maps P' a b c) (hc : ∀ i, Function.Injective (c.f i))
    (al : a.Linear K) (cl : c.Linear K) (w : P'.LeftLinear K) : P.LeftLinear K := by
  intro _ _ _ e r x y
  apply hc
  rw [m, al, w, cl, m]

lemma reflect_rightLinear [Y.Scalar K] [Y'.Scalar K]
    (m : P.Maps P' a b c) (hc : ∀ i, Function.Injective (c.f i))
    (bl : b.Linear K) (cl : c.Linear K) (w : P'.RightLinear K) : P.RightLinear K := by
  intro _ _ _ e r x y
  apply hc
  rw [m, bl, w, cl, m]

end Cx.Pairing.Maps

variable {R : Site} {S : Site} {T : Site}
variable {X : CxSh S} {Y : CxSh S} {Z : CxSh S}
variable {X' : CxSh S} {Y' : CxSh S} {Z' : CxSh S}
variable {A : CxSh T} {B : CxSh T} {C : CxSh T}
variable {K : Type*} [Ring K]

lemma Geom.pushSection_res_comp (f : Geom S T) (X : CxSh S) {U : Sh T} {V : Sh T} (k : V.Hom U) :
    (f.pushSection X V).comp ((f.pushCx X).res k) =
      (X.res (U := f.pullSh U) (V := f.pullSh V) (f.pullHom k)).comp (f.pushSection X U) :=
  rfl

namespace CxSh.Pairing

variable (P : Pairing X Y Z) (f : Geom S T)

def pushPre : Cx.PairingF (f.pushPre X) (f.pushPre Y) (f.pushPre Z) where
  app U := P.onSection (f.overSh U.unop)
  naturality g := P.maps_res (f.overHom g.unop)

def viaPushSection (U : Sh T) :
    Cx.Pairing ((f.pushCx X).sectionCx U)
      ((f.pushCx Y).sectionCx U) ((f.pushCx Z).sectionCx U) :=
  ((P.onSection (f.pullSh U)).pre (f.pushSection X U) (f.pushSection Y U)).post
    (f.sectionsPush Z U)

lemma viaPushSection_maps (U : Sh T) :
    (P.viaPushSection f U).Maps (P.onSection (f.pullSh U))
      (f.pushSection X U) (f.pushSection Y U) (f.pushSection Z U) :=
  fun _ _ _ _ _ _ => f.pushSection_sectionsPush ..

lemma viaPushSection_res {U : Sh T} {V : Sh T} (k : V.Hom U) :
    (P.viaPushSection f U).Maps (P.viaPushSection f V)
      ((f.pushCx X).res k) ((f.pushCx Y).res k) ((f.pushCx Z).res k) := by
  apply (P.viaPushSection_maps f V).reflect (fun i => (f.pushSection_bijective _ _ i).1)
  rw [Geom.pushSection_res_comp, Geom.pushSection_res_comp, Geom.pushSection_res_comp]
  exact (P.maps_res (U := f.pullSh U) (U' := f.pullSh V) (f.pullHom k)).comp
    (P.viaPushSection_maps f U)

def push : Pairing (f.pushCx X) (f.pushCx Y) (f.pushCx Z) :=
  ofPresheaf {
    app U := P.viaPushSection f (T.yon U.unop)
    naturality g := P.viaPushSection_res f (T.yonMap g.unop) }

lemma maps_counit :
    (P.push f).MapsArrow P (f.counitCx X) (f.counitCx Y) (f.counitCx Z) := by
  refine mapsArrow_of_section rfl rfl fun W => ?_
  dsimp only
  rw [push, onSection_ofPresheaf_chart]
  exact P.viaPushSection_maps f _

lemma maps_pushSection (U : Sh T) :
    ((P.push f).onSection U).Maps (P.onSection (f.pullSh U))
      (f.pushSection X U) (f.pushSection Y U) (f.pushSection Z U) :=
  (P.maps_counit f).onSection (.canonical f U)

lemma maps_pushGlobalCx :
    (P.push f).global.Maps P.global
      (f.pushGlobalCx X) (f.pushGlobalCx Y) (f.pushGlobalCx Z) :=
  (P.maps_counit f).global

section
variable {A : CxSh R} {B : CxSh R} {C : CxSh R}
variable {P} {Q : Pairing A B C}

lemma mapsArrow_of_counit
    {a : A.Arrow (f.pushCx X)} {b : B.Arrow (f.pushCx Y)} {c : C.Arrow (f.pushCx Z)}
    (l : a.base = c.base) (r : b.base = c.base)
    (m : Q.MapsArrow P
      ((f.counitCx X).comp a) ((f.counitCx Y).comp b) ((f.counitCx Z).comp c)) :
    Q.MapsArrow (P.push f) a b c := by
  rcases a with ⟨u,_,_⟩
  rcases b with ⟨v,_,_⟩
  rcases c with ⟨g,_,_⟩
  change u = g at l
  change v = g at r
  subst u v
  refine mapsArrow_of_section rfl rfl fun W => ?_
  let U := g.pullSh (R.yon W)
  let k := Sh.Piece.canonical g (R.yon W)
  dsimp only
  apply (P.maps_pushSection f U).reflect (fun i => (f.pushSection_bijective _ _ i).1)
  exact m.onSection (k.trans (.canonical f U))

lemma MapsArrow.intoPush {a b c} (m : Q.MapsArrow P a b c) (g : Geom T R)
    (h : c.base = g.comp f) :
    Q.MapsArrow (P.push f) (f.intoPush g a (m.left.trans h)) (f.intoPush g b (m.right.trans h))
      (f.intoPush g c h) := by
  refine mapsArrow_of_counit f rfl rfl ?_
  rw [Geom.counit_intoPush, Geom.counit_intoPush, Geom.counit_intoPush]
  exact m

end

lemma push_unique {P} {P' : Pairing (f.pushCx X) (f.pushCx Y) (f.pushCx Z)}
    (m : P'.MapsArrow P (f.counitCx X) (f.counitCx Y) (f.counitCx Z)) :
    P.push f = P' := by
  apply ext_onSection
  intro W
  ext i j k e x y
  apply (f.pushSection_bijective _ _ _).1
  rw [P.maps_pushSection f _ e]
  exact (m.onSection (.canonical f (T.yon W)) e x y).symm

lemma push_flip : P.flip.push f = (P.push f).flip :=
  push_unique f (P.maps_counit f).flip

variable {P}

lemma MapsArrow.push {Q : Pairing A B C} {a b c} (m : P.MapsArrow Q a b c)
    {R' : Site} (f : Geom S R) (g : Geom T R') (i : Geom R' R)
    (h : i.comp g = f.comp c.base) :
    (P.push f).MapsArrow (Q.push g)
      (a.push f g i (by rw [m.left]; exact h)) (b.push f g i (by rw [m.right]; exact h))
      (c.push f g i h) :=
  (m.comp (P.maps_counit f)).intoPush g i h.symm

lemma Maps.push {P' : Pairing X' Y' Z'} {a b c} (m : P.Maps P' a b c) :
    (P.push f).Maps (P'.push f) (a.push f) (b.push f) (c.push f) := by
  rw [← mapsArrow_arrow, Hom.arrow_push, Hom.arrow_push, Hom.arrow_push]
  exact m.arrow.push f f (.id _) _

lemma Assoc.push {Q : Pairing Z X' Z'} {P' : Pairing Y X' Y'} {Q' : Pairing X Y' Z'}
    (m : P.Assoc Q P' Q') :
    (P.push f).Assoc (Q.push f) (P'.push f) (Q'.push f) :=
  assoc_of_section fun _ => (P.maps_pushSection f _).reflect_assoc (Q.maps_pushSection f _)
    (P'.maps_pushSection f _) (Q'.maps_pushSection f _)
    (fun _ => (f.pushSection_bijective _ _ _).1) (m.onSection _)

lemma LeftLinear.push [Z.Scalar K] [X.Scalar K] (m : P.LeftLinear K) :
    (P.push f).LeftLinear K :=
  leftLinear_of_section fun _ => (P.maps_pushSection f _).reflect_leftLinear
    (fun _ => (f.pushSection_bijective _ _ _).1) (f.pushSection_linear _ _)
    (f.pushSection_linear _ _) (m.onSection _)

lemma RightLinear.push [Z.Scalar K] [Y.Scalar K] (m : P.RightLinear K) :
    (P.push f).RightLinear K :=
  rightLinear_of_section fun _ => (P.maps_pushSection f _).reflect_rightLinear
    (fun _ => (f.pushSection_bijective _ _ _).1) (f.pushSection_linear _ _)
    (f.pushSection_linear _ _) (m.onSection _)

lemma Bilinear.push [Z.Scalar K] [X.Scalar K] [Y.Scalar K] (m : P.Bilinear K) :
    (P.push f).Bilinear K :=
  bilinear (m.left.push f) (m.right.push f)

lemma DGA.push {P : Pairing X X X} {e : (f.pushCx X).globalCx.E 0}
    (m : P.DGA ((f.pushGlobalCx X).f 0 e)) :
    (P.push f).DGA e :=
  dga_of_section fun _ => (P.maps_pushSection f _).reflect_dga
    (fun _ => (f.pushSection_bijective _ _ _).1) (m.onSection _)

end CxSh.Pairing
end OAI.NumberTheory.Transcendence
