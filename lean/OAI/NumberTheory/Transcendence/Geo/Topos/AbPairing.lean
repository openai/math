module

public import OAI.NumberTheory.Transcendence.Geo.Topos.Pairing
public import OAI.NumberTheory.Transcendence.Geo.Topos.Cohomology

/-!
# Pairings of abelian sheaves

To complexes in one degree: `AbSh.Pairing.single`.
From pairings of complexes: `CxSh.Pairing.term`, `CxSh.Pairing.H`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {S : Site} {T : Site}
variable {K : Type*} [Ring K]
variable {i j k : ℤ}

namespace AbSh

variable {X : AbSh S} {Y : AbSh S} {Z : AbSh S}
variable {X' : AbSh S} {Y' : AbSh S} {Z' : AbSh S}
variable {A : AbSh T} {B : AbSh T} {C : AbSh T}

@[ext] structure Pairing (X : AbSh S) (Y : AbSh S) (Z : AbSh S) where
  app (p : S.pt) : X.stalk p →+ Y.stalk p →+ Z.stalk p
  map : X.sheets.Map₂ Y.sheets Z.sheets (fun p x y => app p x y)

namespace Pairing

variable (P : Pairing X Y Z)

def flip : Pairing Y X Z where
  app p := (P.app p).flip
  map _ _ _ hs ht := P.map ht hs

def pre (a : X'.Hom X) (b : Y'.Hom Y) : Pairing X' Y' Z where
  app p := Cx.biAdd (fun x y => P.app p (a.app p x) (b.app p y)) (by simp) (by simp)
  map _ _ _ hs ht := P.map (a.map hs) (b.map ht)

def post (c : Z.Hom Z') : Pairing X Y Z' where
  app p := Cx.biAdd (fun x y => c.app p (P.app p x y)) (by simp) (by simp)
  map _ _ _ hs ht := c.map (P.map hs ht)

@[simp] lemma flip_app (p x y) : P.flip.app p y x = P.app p x y := rfl
@[simp] lemma pre_app (a : X'.Hom X) (b : Y'.Hom Y) (p x y) :
    (P.pre a b).app p x y = P.app p (a.app p x) (b.app p y) := rfl
@[simp] lemma post_app (c : Z.Hom Z') (p x y) :
    (P.post c).app p x y = c.app p (P.app p x y) := rfl

def Maps (Q : Pairing X' Y' Z') (a : X.Hom X') (b : Y.Hom Y') (c : Z.Hom Z') : Prop :=
  ∀ p x y, c.app p (P.app p x y) = Q.app p (a.app p x) (b.app p y)

structure MapsArrow (P : Pairing X Y Z) (Q : Pairing A B C)
    (a : X.Arrow A) (b : Y.Arrow B) (c : Z.Arrow C) : Prop where
  left : a.base = c.base
  right : b.base = c.base
  app (p : T.pt) (x y) :
    c.app p (P.app _ x y) = Q.app p
      (a.app p ((congrArg (fun f : Geom T S => f p) left.symm) ▸ x))
      (b.app p ((congrArg (fun f : Geom T S => f p) right.symm) ▸ y))

def Assoc (Q : Pairing Z X' Z') (R : Pairing Y X' Y') (D : Pairing X Y' Z') : Prop :=
  ∀ p x y z, Q.app p (P.app p x y) z = D.app p x (R.app p y z)

def LeftLinear (K : Type*) [Ring K] [X.Scalar K] [Z.Scalar K] : Prop :=
  ∀ p (r : K) x y, P.app p (r • x) y = r • P.app p x y

def RightLinear (K : Type*) [Ring K] [Y.Scalar K] [Z.Scalar K] : Prop :=
  ∀ p (r : K) x y, P.app p x (r • y) = r • P.app p x y

structure Bilinear (P : Pairing X Y Z) (K : Type*) [Ring K]
    [X.Scalar K] [Y.Scalar K] [Z.Scalar K] : Prop where
  left : P.LeftLinear K
  right : P.RightLinear K

def const (S : Site) {D E F : Type*} [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]
    (m : D →+ E →+ F) :
    Pairing (AbSh.const S D) (AbSh.const S E) (AbSh.const S F) where
  app _ := m
  map := Sheets.map₂_const S (fun x y => m x y)

def pull (f : Geom T S) : Pairing (f.pullAb X) (f.pullAb Y) (f.pullAb Z) where
  app p := P.app (f p)
  map := f.pull_map₂ P.map

def onSection (U : Sh S) : X.SectionsOn U →+ Y.SectionsOn U →+ Z.SectionsOn U :=
  Cx.biAdd
    (fun s t => ⟨fun p x => P.app p (s p x) (t p x),
      fun _ _ hs => P.map (s.map hs) (t.map hs)⟩)
    (fun s s' t => Sheets.Hom.ext (funext fun p => funext fun x =>
      map_add ((P.app p).flip (t p x)) (s p x) (s' p x)))
    (fun _ _ _ => Sheets.Hom.ext (funext fun _ => funext fun _ => map_add _ _ _))

lemma onSection_app (U : Sh S) (s t p x) :
    P.onSection U s t p x = P.app p (s p x) (t p x) := rfl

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
  obtain rfl : f = f₁ := m.left.symm
  obtain rfl : f = f₂ := m.right.symm
  exact ofHom f ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ m.app

def single (h : i+j=k) : CxSh.Pairing (X.single i) (Y.single j) (Z.single k) where
  app p := Cx.single.pairing h (P.app p)
  map _ _ _ _ hs ht := P.map ((single.val _ _ _).map hs) ((single.val _ _ _).map ht)

lemma single_app (h : i+j=k) (p) :
    (P.single h).app p = Cx.single.pairing h (P.app p) := rfl

lemma single_app_val (h : i+j=k) (p) {m n l : ℤ} (g : m+n=l) (x y) :
    (single.val k Z l).app p (((P.single h).app p).f g x y) =
      P.app p ((single.val i X m).app p x) ((single.val j Y n).app p y) :=
  rfl

abbrev singleZero : CxSh.Pairing (X.single 0) (Y.single 0) (Z.single 0) :=
  P.single (add_zero 0)

variable {P}

lemma MapsArrow.single {Q : Pairing A B C} {a b c}
    (m : P.MapsArrow Q a b c) (h : i+j=k) :
    (P.single h).MapsArrow (Q.single h) (a.single i) (b.single j) (c.single k) := by
  induction m using MapsArrow.inductionOn with | ofHom _ _ _ _ m =>
  exact ⟨rfl,rfl,fun p _ _ _ _ _ _ => Cx.single.ext (m p _ _)⟩

lemma Maps.single {Q : Pairing X' Y' Z'} {a b c}
    (m : P.Maps Q a b c) (h : i+j=k) :
    (P.single h).Maps (Q.single h) (a.single i) (b.single j) (c.single k) :=
  fun p _ _ _ _ _ _ => Cx.single.ext (m p _ _)

lemma Assoc.single {Q : Pairing Z X' Z'} {R : Pairing Y X' Y'} {D : Pairing X Y' Z'}
    (m : P.Assoc Q R D) {ij jk n : ℤ} (h : i+j=ij) (g : j+k=jk) (t : ij+k=n) :
    (P.single h).Assoc (Q.single t) (R.single g) (D.single (by omega)) :=
  fun p _ _ _ _ _ _ _ _ _ _ _ _ => Cx.single.ext (m p _ _ _)

lemma LeftLinear.single [X.Scalar K] [Z.Scalar K]
    (l : P.LeftLinear K) (h : i+j=k) : (P.single h).LeftLinear K :=
  fun p _ _ _ _ r _ _ => Cx.single.ext (l p r _ _)

lemma RightLinear.single [Y.Scalar K] [Z.Scalar K]
    (l : P.RightLinear K) (h : i+j=k) : (P.single h).RightLinear K :=
  fun p _ _ _ _ r _ _ => Cx.single.ext (l p r _ _)

lemma Bilinear.single [X.Scalar K] [Y.Scalar K] [Z.Scalar K]
    (l : P.Bilinear K) (h : i+j=k) : (P.single h).Bilinear K :=
  fun p => ⟨l.left.single h p, l.right.single h p⟩

lemma flip_single (P : Pairing X Y Z) (h : i+j=k) (e : Cx.sign (j*i) = 1) :
    (P.single h).flip = P.flip.single ((add_comm j i).trans h) := by
  ext p m n l g x y
  rw [CxSh.Pairing.flip_app, Cx.Pairing.flip_f_apply]
  by_cases hm : m = j
  · by_cases hn : n = i
    · rw [show m*n = j*i by rw [hm,hn], e, one_smul]
      rfl
    · rw [(Cx.single.subsingleton hn).elim y 0]; simp
  · rw [(Cx.single.subsingleton hm).elim x 0]; simp

lemma flip_singleZero (P : Pairing X Y Z) :
    P.singleZero.flip = P.flip.singleZero :=
  P.flip_single (add_zero 0) rfl

end Pairing
end AbSh

namespace CxSh.Pairing
variable {X : CxSh S} {Y : CxSh S} {Z : CxSh S}
variable {X' : CxSh S} {Y' : CxSh S} {Z' : CxSh S}
variable {A : CxSh T} {B : CxSh T} {C : CxSh T}

variable (P : Pairing X Y Z)

def term (h : i+j=k) : AbSh.Pairing (X.term i) (Y.term j) (Z.term k) :=
  ⟨fun p => (P.app p).f h, P.map h⟩

def H (h : i+j=k) : AbSh.Pairing (X.H i) (Y.H j) (Z.H k) where
  app p := (P.app p).H h
  map := Sheets.Map₂.of_surjective
    (X.cyclesCl i).map (X.cyclesCl_surjective i)
    (Y.cyclesCl j).map (Y.cyclesCl_surjective j) (by
      intro U s t hs ht
      have hs' := (X.cyclesVal i).map hs
      have ht' := (Y.cyclesVal j).map ht
      have hx := fun p x => X.cycle_cyclesVal i p (s p x)
      have hy := fun p x => Y.cycle_cyclesVal j p (t p x)
      exact (Z.good_cl k (P.map h hs' ht') (fun p x => (P.app p).cycle h (hx p x) (hy p x))).congr
        (fun p x => by
          dsimp only
          rw [cyclesCl_apply, cyclesCl_apply, Cx.Pairing.H_cl _ _ (hx p x) (hy p x)]))

lemma term_app (h : i+j=k) (p) : (P.term h).app p = (P.app p).f h := rfl
lemma H_app (h : i+j=k) (p) : (P.H h).app p = (P.app p).H h := rfl

lemma toH_onSection (U : Sh S) (h : i+j=k) (x y) :
    Z.toH U k ((P.onSection U).H h x y) =
      (P.H h).onSection U (X.toH U i x) (Y.toH U j y) :=
  Sheets.Hom.ext (funext fun p => funext fun z => (P.maps_eval U p z).H h x y)

variable {P}

lemma MapsArrow.term {Q : Pairing A B C} {a b c}
    (m : P.MapsArrow Q a b c) (h : i+j=k) :
    (P.term h).MapsArrow (Q.term h) (a.term i) (b.term j) (c.term k) := by
  induction m using MapsArrow.inductionOn with | ofHom _ _ _ _ m =>
  exact ⟨rfl,rfl,fun p => m p h⟩

lemma Maps.term {Q : Pairing X' Y' Z'} {a b c}
    (m : P.Maps Q a b c) (h : i+j=k) :
    (P.term h).Maps (Q.term h) (a.term i) (b.term j) (c.term k) :=
  fun p => m p h

lemma MapsArrow.H {Q : Pairing A B C} {a b c}
    (m : P.MapsArrow Q a b c) (h : i+j=k) :
    (P.H h).MapsArrow (Q.H h) (a.H i) (b.H j) (c.H k) := by
  induction m using MapsArrow.inductionOn with | ofHom _ _ _ _ m =>
  exact ⟨rfl,rfl,fun p => (m p).H h⟩

lemma Maps.H {Q : Pairing X' Y' Z'} {a b c}
    (m : P.Maps Q a b c) (h : i+j=k) :
    (P.H h).Maps (Q.H h) (a.H i) (b.H j) (c.H k) :=
  fun p => (m p).H h

lemma Assoc.term {Q : Pairing Z X' Z'} {R : Pairing Y X' Y'} {D : Pairing X Y' Z'}
    (m : P.Assoc Q R D) {ij jk n : ℤ} (h : i+j=ij) (g : j+k=jk) (t : ij+k=n) :
    (P.term h).Assoc (Q.term t) (R.term g) (D.term (by omega)) :=
  fun p => m p h g t

lemma LeftLinear.term [X.Scalar K] [Z.Scalar K]
    (l : P.LeftLinear K) (h : i+j=k) : (P.term h).LeftLinear K :=
  fun p => l p h

lemma RightLinear.term [Y.Scalar K] [Z.Scalar K]
    (l : P.RightLinear K) (h : i+j=k) : (P.term h).RightLinear K :=
  fun p => l p h

lemma Bilinear.term [X.Scalar K] [Y.Scalar K] [Z.Scalar K]
    (l : P.Bilinear K) (h : i+j=k) : (P.term h).Bilinear K :=
  ⟨l.left.term h, l.right.term h⟩

lemma Assoc.H {Q : Pairing Z X' Z'} {R : Pairing Y X' Y'} {D : Pairing X Y' Z'}
    (m : P.Assoc Q R D) {ij jk n : ℤ} (h : i+j=ij) (g : j+k=jk) (t : ij+k=n) :
    (P.H h).Assoc (Q.H t) (R.H g) (D.H (by omega)) :=
  fun p => (m p).H h g t

lemma LeftLinear.H [X.Scalar K] [Z.Scalar K]
    (l : P.LeftLinear K) (h : i+j=k) : (P.H h).LeftLinear K :=
  fun p => (l p).H h

lemma RightLinear.H [Y.Scalar K] [Z.Scalar K]
    (l : P.RightLinear K) (h : i+j=k) : (P.H h).RightLinear K :=
  fun p => (l p).H h

lemma Bilinear.H [X.Scalar K] [Y.Scalar K] [Z.Scalar K]
    (l : P.Bilinear K) (h : i+j=k) : (P.H h).Bilinear K :=
  ⟨l.left.H h, l.right.H h⟩

end CxSh.Pairing
end OAI.NumberTheory.Transcendence
