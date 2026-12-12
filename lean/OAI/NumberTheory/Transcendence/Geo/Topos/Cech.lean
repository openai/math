module

public import OAI.NumberTheory.Transcendence.Geo.Topos.GodAug

/-!
# Čech-type descent (in a fixed site)

Let X be a semisimplicial object in sheaves of sets, augmented to U.
Suppose at every stalk there is an extra degeneracy (`Extra`).
Then for bounded below complexes we have a quasi-isomorphism from
derived sections on U to the total of derived sections on X.

This follows directly from exactness of the augmented face complex
in each fixed cochain degree. Namely in terms of cochain data this
is the product over points of the face complexes of all functions,
so we can use the extra degeneracy. No compatibility with the
vertical differential required.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Sh

variable {S : Site} {T : Site}

structure Semi (X : ℕ → Sh S) where
  face {n} (i : Fin (n+2)) : (X (n+1)).Hom (X n)
  face_face {n} {i j : Fin (n+2)} (h : i ≤ j) :
    (face i).comp (face j.succ) = (face j).comp (face i.castSucc)

namespace Semi

variable {X : ℕ → Sh S} (F : Semi X) {U : Sh S}
variable {K : Type*} [Ring K]

lemma face_face_apply {n} {i j : Fin (n+2)} (h : i ≤ j) (p) (x : X (n+2) p) :
    F.face i p (F.face j.succ p x) = F.face j p (F.face i.castSucc p x) :=
  congrArg (fun f => f p x) (F.face_face h)

def IsAug (a : (X 0).Hom U) : Prop :=
  a.comp (F.face 0) = a.comp (F.face 1)

variable (A : CxSh S)

@[implicit_reducible]
def sec : Cx.Semi (fun n => A.sectionCx (X n)) where
  face i := A.res (F.face i)
  face_face h := congrArg A.res (F.face_face h)

instance [A.Scalar K] : (F.sec A).IsLinear K where
  linear _ := A.res_linear _

abbrev cochains : Cx.Semi (fun n => A.cochains (X n)) :=
  F.sec A.god

variable {F} {a : (X 0).Hom U}

lemma IsAug.apply (h : F.IsAug a) (p x) :
    a p (F.face 0 p x) = a p (F.face 1 p x) :=
  congrArg (fun f : (X 1).Hom U => f p x) h

lemma IsAug.sec (h : F.IsAug a) : (F.sec A).IsAug (A.res a) :=
  congrArg A.res h

lemma IsAug.cochains (h : F.IsAug a) : (F.cochains A).IsAug (A.god.res a) :=
  h.sec _

variable (F) {A}

def secMap {B : CxSh S} (f : A.Hom B) :
    (F.sec A).Hom (F.sec B) where
  app n := f.onSection (X n)
  comm _ := rfl

def cochainsMap {B : CxSh S} (f : A.Hom B) :
    (F.cochains A).Hom (F.cochains B) where
  app n := f.onCochains (X n)
  comm _ := rfl

/-- Levelwise from sections to derived sections. -/
def into (A : CxSh S) : (F.sec A).Hom (F.cochains A) where
  app n := A.intoCochains (X n)
  comm _ := rfl

lemma into_aug (ha : F.IsAug a) (A : CxSh S) :
    ((F.cochains A).aug _ (ha.cochains A)).comp (A.intoCochains U) =
      (F.into A).tot.comp ((F.sec A).aug _ (ha.sec A)) :=
  Cx.Semi.map_aug _ _ _ _ rfl

lemma into_qiso (h : ∀ n, (A.intoCochains (X n)).Qiso) :
    (F.into A).tot.Qiso :=
  (F.into A).qiso_tot h

lemma into_qisoLE {b} (h : ∀ n, (A.intoCochains (X n)).QisoLE b) :
    (F.into A).tot.QisoLE b :=
  (F.into A).tower.qisoLE_tot h

/-! ### Extra degeneracy and descent -/

structure Extra (a : (X 0).Hom U) (p : S.pt) where
  r : U p → X 0 p
  s (n : ℕ) : X n p → X (n+1) p
  retract (x) : a p (r x) = x
  s_zero (n x) : F.face 0 p (s n x) = x
  s_one (x) : F.face 1 p (s 0 x) = r (a p x)
  s_succ {n} (i : Fin (n+2)) (x) :
    F.face i.succ p (s (n+1) x) = s n (F.face i p x)

open Cx.Semi (alt)

variable (A)

lemma dataEval_d (n i) (z : (A.cochains (X n)).E i) (p) (x : X (n+1) p) :
    A.dataEval _ p x i (((F.cochains A).tower.d n).f i z) =
      alt (fun j => A.dataEval _ p (F.face j p x) i z) := by
  rw [Cx.Semi.tower_d, Cx.Semi.alt_f, Cx.Semi.alt_apply, Cx.Semi.map_alt]
  rfl

section
variable {A F}
variable (he : ∀ p, Nonempty (F.Extra a p))

include he

lemma aug_injective (i) : Function.Injective ((A.god.res a).f i) := by
  intro z y h
  refine A.dataEval_ext fun p x => ?_
  obtain ⟨e⟩ := he p
  rw [← e.retract x]
  exact congrArg (A.dataEval (X 0) p (e.r x) i) h

lemma exact_aug (ha : F.IsAug a) (i) :
    Function.Exact ((A.god.res a).f i) (((F.cochains A).tower.d 0).f i) := by
  intro z
  constructor
  · intro h
    let e := fun p => (he p).some
    obtain ⟨y,w⟩ := (A.dataEval_bijective U i).2 (fun p x => A.dataEval _ p ((e p).r x) i z)
    refine ⟨y,A.dataEval_ext fun p x => ?_⟩
    refine (congrFun (congrFun w p) (a p x)).trans ?_
    have d := (F.dataEval_d A 0 i z p ((e p).s 0 x)).symm
    rw [h, map_zero, Cx.Semi.alt_succ, sub_eq_zero] at d
    simpa [Cx.Semi.alt_succ, (e p).s_zero, (e p).s_one] using d.symm
  · rintro ⟨_,rfl⟩
    exact Cx.Hom.congr_f (ha.cochains A).w _

lemma exact_d (n i) :
    Function.Exact (((F.cochains A).tower.d n).f i) (((F.cochains A).tower.d (n+1)).f i) := by
  intro z
  constructor
  · intro h
    let e := fun p => (he p).some
    obtain ⟨y,w⟩ := (A.dataEval_bijective (X n) i).2
      (fun p x => A.dataEval _ p ((e p).s n x) i z)
    refine ⟨y,A.dataEval_ext fun p x => ?_⟩
    have s (x' : X n p) :
        A.dataEval _ p x' i y = A.dataEval _ p ((e p).s n x') i z :=
      congrFun (congrFun w p) x'
    have d := (F.dataEval_d A (n+1) i z p ((e p).s _ x)).symm
    rw [h, map_zero, Cx.Semi.alt_succ, (e p).s_zero, sub_eq_zero] at d
    simp only [(e p).s_succ, ← s] at d
    rw [F.dataEval_d]
    exact d.symm
  · rintro ⟨_,rfl⟩
    exact Cx.Hom.congr_f ((F.cochains A).tower.d_d n) _

end

theorem qiso_aug_of_extra (ha : F.IsAug a)
    (hb : A.BoundedBelow) (he : ∀ p, Nonempty (F.Extra a p)) :
    ((F.cochains A).aug _ (ha.cochains A)).Qiso := by
  obtain ⟨_,hb⟩ := hb
  exact Cx.Tower.qiso_aug _ _ (fun n => hb.cochains (X n))
    (aug_injective he) (exact_aug he ha) (exact_d he)

/-! ### Inverse image -/

@[implicit_reducible]
def pull (f : Geom T S) : Semi (fun n => f.pullSh (X n)) where
  face i := f.pullHom (F.face i)
  face_face h := congrArg f.pullHom (F.face_face h)

variable {F}

lemma IsAug.pull (ha : F.IsAug a) (f : Geom T S) :
    (F.pull f).IsAug (U := f.pullSh U) (f.pullHom a) :=
  congrArg f.pullHom ha

def Extra.pull (f : Geom T S) (p : T.pt) (e : F.Extra a (f p)) :
    (F.pull f).Extra (U := f.pullSh U) (f.pullHom a) p where
  r := e.r
  s := e.s
  retract := e.retract
  s_zero := e.s_zero
  s_one := e.s_one
  s_succ := e.s_succ

/-! ### Morphisms -/

variable {R : Site}
variable {Y : ℕ → Sh T} {Z : ℕ → Sh R} {V : Sh T}
variable {G : Semi Y} {J : Semi Z}

structure Piece (F : Semi X) (G : Semi Y) (f : Geom T S) where
  app (n : ℕ) : Sh.Piece f (X n) (Y n)
  comm {n} (i : Fin (n+2)) (p : T.pt) (x : Y (n+1) p) :
    (app n).app p (G.face i p x) = F.face i (f p) ((app (n+1)).app p x)

namespace Piece

variable {f : Geom T S} {g : Geom R T}

def canonical (F : Semi X) (f : Geom T S) : F.Piece (F.pull f) f where
  app _ := .canonical f _
  comm _ _ _ := rfl

def id (F : Semi X) : F.Piece F (.id _) where
  app _ := .id _
  comm _ _ _ := rfl

def trans (k : F.Piece G f) (l : G.Piece J g) : F.Piece J (f.comp g) where
  app n := (k.app n).trans (l.app n)
  comm i p x :=
    (congrArg ((k.app _).app _) (l.comm i p x)).trans (k.comm ..)

variable {A} {B : CxSh T} {C : CxSh R}

def sec (u : A.Arrow B) (k : F.Piece G u.base) :
    (F.sec A).Hom (G.sec B) where
  app n := u.onSection (k.app n)
  comm i := congrArg u.onSection
    (show (k.app _).pre (G.face i) = (k.app _).post (F.face i) from
      Sh.Piece.ext (k.comm i))

def cochains (u : A.Arrow B) (k : F.Piece G u.base) :
    (F.cochains A).Hom (G.cochains B) where
  app n := u.onCochains (k.app n)
  comm i := (k.sec u.god).comm i

lemma sec_id : (id F).sec (.id A) = .id _ := rfl

lemma sec_trans (u : A.Arrow B) (v : B.Arrow C)
    (k : F.Piece G u.base) (l : G.Piece J v.base) :
    (k.trans l).sec (v.comp u) = (l.sec v).comp (k.sec u) := rfl

lemma cochains_id : (id F).cochains (.id A) = .id _ :=
  Cx.Semi.Hom.ext fun _ => CxSh.Arrow.onCochains_id

lemma cochains_trans (u : A.Arrow B) (v : B.Arrow C)
    (k : F.Piece G u.base) (l : G.Piece J v.base) :
    (k.trans l).cochains (v.comp u) = (l.cochains v).comp (k.cochains u) :=
  Cx.Semi.Hom.ext fun _ => v.onCochains_comp ..

lemma cochains_congr {u v : A.Arrow B} {k : F.Piece G u.base} {l : F.Piece G v.base}
    (h : u = v)
    (e : ∀ n p (w : u.base p = v.base p) x, w ▸ (k.app n).app p x = (l.app n).app p x) :
    k.cochains u = l.cochains v :=
  Cx.Semi.Hom.ext fun n => CxSh.Arrow.onCochains_congr h (e n)

lemma into (u : A.Arrow B) (k : F.Piece G u.base) :
    (G.into B).comp (k.sec u) = (k.cochains u).comp (F.into A) :=
  Cx.Semi.Hom.ext fun _ => u.intoCochains ..

variable {b : (Y 0).Hom V}

lemma sec_aug (u : A.Arrow B) (k : F.Piece G u.base)
    (ha : F.IsAug a) (hb : G.IsAug b) (i : Sh.Piece u.base U V)
    (h : ∀ p x, i.app p (b p x) = a _ ((k.app 0).app p x)) :
    ((G.sec B).aug _ (hb.sec B)).comp (u.onSection i) =
      (k.sec u).tot.comp ((F.sec A).aug _ (ha.sec A)) :=
  Cx.Semi.map_aug _ _ _ _ (congrArg u.onSection
    (show i.pre b = (k.app 0).post a from Sh.Piece.ext h))

lemma cochains_aug (u : A.Arrow B) (k : F.Piece G u.base)
    (ha : F.IsAug a) (hb : G.IsAug b) (i : Sh.Piece u.base U V)
    (h : ∀ p x, i.app p (b p x) = a _ ((k.app 0).app p x)) :
    ((G.cochains B).aug _ (hb.cochains B)).comp (u.onCochains i) =
      (k.cochains u).tot.comp ((F.cochains A).aug _ (ha.cochains A)) :=
  k.sec_aug u.god ha hb i h

end Piece
end Semi
end OAI.NumberTheory.Transcendence.Sh
