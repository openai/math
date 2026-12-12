module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Pairing
public import OAI.NumberTheory.Transcendence.Geo.Topos.PushCx

/-!
# Pairings of complexes of sheaves

API patterned on that of `Cx.Pairing`. Use `onSection`, `global`, `pull`.
`P.MapsArrow Q a b c` includes equality of bases; if all bases are
defeq, construct by `⟨rfl,rfl,h⟩` and use `m.app p`.
`P.Maps Q` uses ordinary maps of complexes of sheaves.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {R : Site} {S : Site} {T : Site}
variable {X : CxSh S} {Y : CxSh S} {Z : CxSh S}
variable {X' : CxSh S} {Y' : CxSh S} {Z' : CxSh S}
variable {A : CxSh T} {B : CxSh T} {C : CxSh T}
variable {K : Type*} [Ring K]

namespace Sh.Piece

variable {f g : Geom S T} {U : Sh T} {V : Sh S}

/-- Transport along an equality of bases. The action on stalks
only takes a transport hit if the point images change. -/
@[implicit_reducible]
def rebase (k : Piece f U V) (h : f = g) : Piece g U V where
  app p x := (congrArg (fun f : Geom S T => f p) h) ▸ k.app p x
  map := by cases h; exact k.map

@[simp] lemma rebase_rfl (k : Piece f U V) : k.rebase rfl = k := rfl

end Sh.Piece

namespace CxSh

structure Pairing (X : CxSh S) (Y : CxSh S) (Z : CxSh S) where
  app (p : S.pt) : Cx.Pairing (X.stalk p) (Y.stalk p) (Z.stalk p)
  map {i j k : ℤ} (h : i+j=k) :
    (X.sheets i).Map₂ (Y.sheets j) (Z.sheets k) (fun p x y => (app p).f h x y)

namespace Pairing

variable (P : Pairing X Y Z)

lemma app_injective : Function.Injective (app : Pairing X Y Z → _) := by
  rintro ⟨⟩ ⟨⟩ e; cases e; rfl

@[ext] lemma ext {P Q : Pairing X Y Z}
    (h : ∀ p, P.app p = Q.app p) : P = Q :=
  app_injective (funext h)

def flip : Pairing Y X Z where
  app p := (P.app p).flip
  map {i j k} h _ _ _ hs ht := (P.map (by omega) ht hs).zsmul (Cx.sign (i*j))

def pre (a : X'.Hom X) (b : Y'.Hom Y) : Pairing X' Y' Z where
  app p := (P.app p).pre (a.app p) (b.app p)
  map h _ _ _ hs ht := P.map h (a.map _ hs) (b.map _ ht)

def post (c : Z.Hom Z') : Pairing X Y Z' where
  app p := (P.app p).post (c.app p)
  map h _ _ _ hs ht := c.map _ (P.map h hs ht)

@[simp] lemma flip_app (p) : P.flip.app p = (P.app p).flip := rfl

@[simp] lemma flip_flip : P.flip.flip = P := ext fun p => (P.app p).flip_flip

@[simp] lemma pre_app (a : X'.Hom X) (b : Y'.Hom Y) (p) :
    (P.pre a b).app p = (P.app p).pre (a.app p) (b.app p) := rfl

@[simp] lemma post_app (c : Z.Hom Z') (p) :
    (P.post c).app p = (P.app p).post (c.app p) := rfl

def Assoc (Q : Pairing Z X' Z') (P' : Pairing Y X' Y') (Q' : Pairing X Y' Z') : Prop :=
  ∀ p, (P.app p).Assoc (Q.app p) (P'.app p) (Q'.app p)

def Maps (Q : Pairing X' Y' Z') (a : X.Hom X') (b : Y.Hom Y') (c : Z.Hom Z') : Prop :=
  ∀ p, (P.app p).Maps (Q.app p) (a.app p) (b.app p) (c.app p)

lemma maps_iff (Q : Pairing X' Y' Z') (a b c) :
    P.Maps Q a b c ↔ P.post c = Q.pre a b :=
  (forall_congr' fun _ => Cx.Pairing.maps_iff ..).trans
    ⟨fun h => ext h, fun e p => congrArg (fun P => app P p) e⟩

lemma maps_id : P.Maps P (.id X) (.id Y) (.id Z) :=
  fun _ _ _ _ _ _ _ => rfl

def pull (f : Geom T S) :
    Pairing (f.pullCx X) (f.pullCx Y) (f.pullCx Z) where
  app p := P.app (f p)
  map h := f.pull_map₂ (P.map h)

lemma pull_app (f : Geom T S) (p) : (P.pull f).app p = P.app (f p) := rfl

structure MapsArrow (P : Pairing X Y Z) (Q : Pairing A B C)
    (a : X.Arrow A) (b : Y.Arrow B) (c : Z.Arrow C) : Prop where
  left : a.base = c.base
  right : b.base = c.base
  app (p : T.pt) :
    (P.app (c.base p)).Maps (Q.app p)
      ((congrArg (fun f : Geom T S => f p) left) ▸ a.app p)
      ((congrArg (fun f : Geom T S => f p) right) ▸ b.app p)
      (c.app p)

/-- Reduce properties of MapsArrow to a common definitional base. -/
@[elab_as_elim] lemma MapsArrow.inductionOn
    {P : Pairing X Y Z} {Q : Pairing A B C}
    {motive : ∀ {a b c}, P.MapsArrow Q a b c → Prop}
    {a : X.Arrow A} {b : Y.Arrow B} {c : Z.Arrow C}
    (m : P.MapsArrow Q a b c)
    (ofHom : ∀ (f : Geom T S) (a b c) (m : (P.pull f).Maps Q a b c),
      @motive (.ofHom f a) (.ofHom f b) (.ofHom f c) ⟨rfl,rfl,m⟩) :
    motive m := by
  rcases a with ⟨f₁,a,ha⟩
  rcases b with ⟨f₂,b,hb⟩
  rcases c with ⟨f,c,hc⟩
  obtain rfl : f₁ = f := m.left
  obtain rfl : f₁ = f₂ := m.right.symm
  exact ofHom f₁ ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ m.app

lemma MapsArrow.flip {P : Pairing X Y Z} {Q : Pairing A B C}
    {a b c} (m : P.MapsArrow Q a b c) :
    P.flip.MapsArrow Q.flip b a c :=
  ⟨m.right,m.left,fun p => (m.app p).flip⟩

lemma MapsArrow.comp {A' : CxSh R} {B' : CxSh R} {C' : CxSh R}
    {P : Pairing X Y Z} {Q : Pairing A B C} {Q' : Pairing A' B' C'}
    {a b c a' b' c'}
    (n : Q.MapsArrow Q' a' b' c') (m : P.MapsArrow Q a b c) :
    P.MapsArrow Q' (a'.comp a) (b'.comp b) (c'.comp c) := by
  induction m using MapsArrow.inductionOn with | ofHom f _ _ _ m =>
  induction n using MapsArrow.inductionOn with | ofHom g _ _ _ n =>
  exact ⟨rfl,rfl,fun p => (n p).comp (m (g p))⟩

lemma mapsArrow_arrow (Q : Pairing X' Y' Z') (a b c) :
    P.MapsArrow Q (Hom.arrow a) (Hom.arrow b) (Hom.arrow c) ↔ P.Maps Q a b c :=
  ⟨fun m => m.app, fun m => ⟨rfl,rfl,m⟩⟩

lemma Maps.arrow {P : Pairing X Y Z} {Q : Pairing X' Y' Z'}
    {a b c} (m : P.Maps Q a b c) : P.MapsArrow Q a.arrow b.arrow c.arrow :=
  ⟨rfl,rfl,m⟩

lemma mapsArrow_id : P.MapsArrow P (.id X) (.id Y) (.id Z) :=
  P.maps_id.arrow

lemma Maps.flip {P : Pairing X Y Z} {Q : Pairing X' Y' Z'}
    {a b c} (m : P.Maps Q a b c) :
    P.flip.Maps Q.flip b a c := fun p => (m p).flip

lemma Maps.comp {X'' : CxSh S} {Y'' : CxSh S} {Z'' : CxSh S}
    {P : Pairing X Y Z} {Q : Pairing X' Y' Z'} {Q' : Pairing X'' Y'' Z''}
    {a b c a' b' c'}
    (n : Q.Maps Q' a' b' c') (m : P.Maps Q a b c) :
    P.Maps Q' (a'.comp a) (b'.comp b) (c'.comp c) :=
  fun p => (n p).comp (m p)

def onSection (U : Sh S) :
    Cx.Pairing (X.sectionCx U) (Y.sectionCx U) (Z.sectionCx U) where
  f {i j k} h :=
    let val := fun (s : (X.sectionCx U).E i) (t : (Y.sectionCx U).E j) p x =>
      (P.app p).f h ((X.sectionEval U p x).f i s) ((Y.sectionEval U p x).f j t)
    Cx.biAdd (fun s t => Z.mkSection (val s t)
      (fun _ _ hx => P.map h (X.map_sectionEval s hx) (Y.map_sectionEval t hx)))
      (fun s s' t => section_ext fun p x => by
        change val (s+s') t p x = val s t p x + val s' t p x
        simp [val])
      (fun s t t' => section_ext fun p x => by
        change val s (t+t') p x = val s t p x + val s t' p x
        simp [val])
  leibniz h hi hj hk _ _ := section_ext fun p _ => (P.app p).leibniz h hi hj hk _ _

variable (U : Sh S)

lemma maps_eval (p : S.pt) (x : U p) :
    (P.onSection U).Maps (P.app p) (X.sectionEval U p x)
      (Y.sectionEval U p x) (Z.sectionEval U p x) :=
  fun _ _ _ _ _ _ => rfl

lemma eval_onSection (p : S.pt) (x : U p) {i j k : ℤ} (h : i+j=k) (s t) :
    (Z.sectionEval U p x).f k ((P.onSection U).f h s t) =
      (P.app p).f h ((X.sectionEval U p x).f i s) ((Y.sectionEval U p x).f j t) :=
  rfl

lemma pre_onSection (a : X'.Hom X) (b : Y'.Hom Y) :
    (P.pre a b).onSection U =
      (P.onSection U).pre (a.onSection U) (b.onSection U) := rfl

lemma post_onSection (c : Z.Hom Z') :
    (P.post c).onSection U =
      (P.onSection U).post (c.onSection U) := rfl

lemma flip_onSection : P.flip.onSection U = (P.onSection U).flip := rfl

variable {U}

lemma maps_res {U' : Sh S} (k : U'.Hom U) :
    (P.onSection U).Maps (P.onSection U') (X.res k) (Y.res k) (Z.res k) :=
  fun _ _ _ _ _ _ => rfl

def presheaf : Cx.PairingF X.presheaf Y.presheaf Z.presheaf where
  app U := P.onSection (S.yon U.unop)
  naturality g := P.maps_res (S.yonMap g.unop)

abbrev global : Cx.Pairing X.globalCx Y.globalCx Z.globalCx :=
  P.onSection (Sh.const S Unit)

section

variable {P} {P' : Pairing X' Y' Z'} {Q : Pairing A B C} {V : Sh T}

lemma MapsArrow.onSection {a b c} (m : P.MapsArrow Q a b c) (k : Sh.Piece c.base U V) :
    (P.onSection U).Maps (Q.onSection V)
      (a.onSection (k.rebase m.left.symm))
      (b.onSection (k.rebase m.right.symm)) (c.onSection k) := by
  induction m using MapsArrow.inductionOn with | ofHom f _ _ _ m =>
  exact fun _ _ _ h _ _ => section_ext fun p _ => m p h _ _

lemma MapsArrow.global {a b c} (m : P.MapsArrow Q a b c) :
    P.global.Maps Q.global a.global b.global c.global := by
  induction m using MapsArrow.inductionOn with | ofHom f _ _ _ m =>
  exact fun _ _ _ h _ _ => section_ext fun p _ => m p h _ _

lemma Maps.onSection {a b c} (m : P.Maps P' a b c) (U : Sh S) :
    (P.onSection U).Maps (P'.onSection U)
      (a.onSection U) (b.onSection U) (c.onSection U) :=
  m.arrow.onSection (.id _)

lemma Maps.presheaf {a b c} (m : P.Maps P' a b c) :
    P.presheaf.Maps P'.presheaf a.presheaf b.presheaf c.presheaf :=
  fun _ => m.onSection _

lemma mapsArrow_of_section {a : X.Arrow A} {b : Y.Arrow B} {c : Z.Arrow C}
    (l : a.base = c.base) (r : b.base = c.base)
    (h : ∀ (W : S.Obj),
      let k := Sh.Piece.canonical c.base (S.yon W)
      (P.onSection (S.yon W)).Maps (Q.onSection (c.base.pullSh (S.yon W)))
        (a.onSection (k.rebase l.symm)) (b.onSection (k.rebase r.symm)) (c.onSection k)) :
    P.MapsArrow Q a b c := by
  rcases a with ⟨u,_,_⟩
  rcases b with ⟨v,_,_⟩
  rcases c with ⟨f,_,_⟩
  change u = f at l
  change v = f at r
  subst u v
  refine ⟨rfl,rfl,?_⟩
  intro p i j k e x y
  obtain ⟨W,w,s,t,rfl,rfl⟩ := X.chartEval_surj₂ Y i j x y
  exact congrArg ((C.sectionEval (f.pullSh (S.yon W)) p w).f k) (h W e s t)

lemma maps_of_presheaf {a : X.Hom X'} {b : Y.Hom Y'} {c : Z.Hom Z'}
    (m : P.presheaf.Maps P'.presheaf a.presheaf b.presheaf c.presheaf) :
    P.Maps P' a b c := by
  intro p i j k e x y
  obtain ⟨W,w,s,t,rfl,rfl⟩ := X.chartEval_surj₂ Y i j x y
  exact congrArg ((Z'.chartEval w).f k) (m _ e s t)

end

lemma ext_onSection {P Q : Pairing X Y Z}
    (h : ∀ W : S.Obj, P.onSection (S.yon W) = Q.onSection (S.yon W)) : P = Q := by
  ext p i j k e x y
  obtain ⟨W,w,s,t,rfl,rfl⟩ := X.chartEval_surj₂ Y i j x y
  exact congrArg (fun R => (Z.chartEval w).f k (Cx.Pairing.f R e s t)) (h W)

lemma Assoc.onSection {P : Pairing X Y Z} {Q : Pairing Z X' Z'} {R' : Pairing Y X' Y'}
    {S' : Pairing X Y' Z'} (m : P.Assoc Q R' S') (U : Sh S) :
    (P.onSection U).Assoc (Q.onSection U) (R'.onSection U) (S'.onSection U) :=
  fun _ _ _ _ _ _ h g t _ _ _ => section_ext fun p _ => m p h g t _ _ _

def LeftLinear (K : Type*) [Ring K] [X.Scalar K] [Z.Scalar K] : Prop :=
  ∀ p, (P.app p).LeftLinear K

def RightLinear (K : Type*) [Ring K] [Y.Scalar K] [Z.Scalar K] : Prop :=
  ∀ p, (P.app p).RightLinear K

def Bilinear (K : Type*) [Ring K] [X.Scalar K] [Y.Scalar K] [Z.Scalar K] : Prop :=
  ∀ p, (P.app p).Bilinear K

section

variable {P} [Z.Scalar K]

lemma LeftLinear.flip [X.Scalar K] (h : P.LeftLinear K) : P.flip.RightLinear K :=
  fun p => (h p).flip

lemma LeftLinear.pull [X.Scalar K] (h : P.LeftLinear K) (f : Geom T S) :
    (P.pull f).LeftLinear K := fun p => h (f p)

lemma LeftLinear.onSection [X.Scalar K] (h : P.LeftLinear K) (U : Sh S) :
    (P.onSection U).LeftLinear K :=
  fun _ _ _ e r _ _ => section_ext fun p _ => h p e r _ _

lemma RightLinear.flip [Y.Scalar K] (h : P.RightLinear K) : P.flip.LeftLinear K :=
  fun p => (h p).flip

lemma RightLinear.pull [Y.Scalar K] (h : P.RightLinear K) (f : Geom T S) :
    (P.pull f).RightLinear K := fun p => h (f p)

lemma RightLinear.onSection [Y.Scalar K] (h : P.RightLinear K) (U : Sh S) :
    (P.onSection U).RightLinear K :=
  fun _ _ _ e r _ _ => section_ext fun p _ => h p e r _ _

variable [X.Scalar K] [Y.Scalar K]

lemma Bilinear.left (h : P.Bilinear K) : P.LeftLinear K := fun p => (h p).left
lemma Bilinear.right (h : P.Bilinear K) : P.RightLinear K := fun p => (h p).right
lemma bilinear (hl : P.LeftLinear K) (hr : P.RightLinear K) : P.Bilinear K :=
  fun p => ⟨hl p, hr p⟩

lemma Bilinear.flip (h : P.Bilinear K) : P.flip.Bilinear K := fun p => (h p).flip

lemma Bilinear.pre [X'.Scalar K] [Y'.Scalar K]
    (h : P.Bilinear K) {a : X'.Hom X} {b : Y'.Hom Y}
    (ha : a.Linear K) (hb : b.Linear K) :
    (P.pre a b).Bilinear K :=
  fun p => (h p).pre (ha p) (hb p)

lemma Bilinear.post [Z'.Scalar K] (h : P.Bilinear K)
    {c : Z.Hom Z'} (hc : c.Linear K) :
    (P.post c).Bilinear K := fun p => (h p).post (hc p)

lemma Bilinear.pull (h : P.Bilinear K) (f : Geom T S) :
    (P.pull f).Bilinear K := fun p => h (f p)

lemma Bilinear.onSection (h : P.Bilinear K) (U : Sh S) :
    (P.onSection U).Bilinear K :=
  ⟨h.left.onSection U, h.right.onSection U⟩

lemma Bilinear.presheaf (h : P.Bilinear K) :
    P.presheaf.Bilinear K := fun _ => h.onSection _

lemma Bilinear.global (h : P.Bilinear K) :
    P.global.Bilinear K := h.onSection _

end

section
attribute [local instance] scalarInt
lemma bilinear_int : P.Bilinear ℤ := fun p => (P.app p).bilinear_int
end

def DGA (P : Pairing X X X) (e : X.globalCx.E 0) : Prop :=
  ∀ p, (P.app p).DGA ((X.sectionEval (Sh.const S Unit) p ()).f 0 e)

lemma DGA.assoc {P : Pairing X X X} {e} (h : P.DGA e) :
    P.Assoc P P P := fun p => (h p).assoc

end Pairing
end CxSh

def Sh.toUnit (U : Sh S) : U.Hom (Sh.const S Unit) :=
  ⟨fun _ _ => (), fun _ _ _ => Sheets.global_const S () _⟩

namespace CxSh

abbrev globalRes (X : CxSh S) (U : Sh S) : X.globalCx ⟶ₖ X.sectionCx U :=
  X.res U.toUnit

namespace Pairing

lemma DGA.onSection {P : Pairing X X X} {e} (h : P.DGA e) (U : Sh S) :
    (P.onSection U).DGA ((X.globalRes U).f 0 e) where
  assoc := h.assoc.onSection U
  cycle_one := section_ext fun p _ => (h p).cycle_one
  one_mul _ := section_ext fun p _ => (h p).one_mul _
  mul_one _ := section_ext fun p _ => (h p).mul_one _

lemma DGA.global {P : Pairing X X X} {e} (h : P.DGA e) :
    P.global.DGA e := h.onSection _

end Pairing
end CxSh

namespace CxSh.Pairing

variable {D : Cx} {E : Cx} {F : Cx} {D' : Cx} {E' : Cx} {F' : Cx}

def const (S : Site) (p : Cx.Pairing D E F) :
    Pairing (CxSh.const S D) (CxSh.const S E) (CxSh.const S F) where
  app _ := p
  map h := Sheets.map₂_const S (fun x y => p.f h x y)

lemma const_app (p : Cx.Pairing D E F) (x : S.pt) : (const S p).app x = p := rfl

lemma mapsArrow_const {p : Cx.Pairing D E F} {q : Cx.Pairing D' E' F'}
    {a b c} (h : p.Maps q a b c) (f : Geom T S) :
    (const S p).MapsArrow (const T q) (.const f a) (.const f b) (.const f c) :=
  ⟨rfl,rfl,fun _ => h⟩

lemma bilinear_const [D.Scalar K] [E.Scalar K] [F.Scalar K]
    (S : Site) {p : Cx.Pairing D E F} (h : p.Bilinear K) :
    (const S p).Bilinear K := fun _ => h

end CxSh.Pairing
end OAI.NumberTheory.Transcendence
