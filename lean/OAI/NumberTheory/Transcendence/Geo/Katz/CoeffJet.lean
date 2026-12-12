module

public import OAI.NumberTheory.Transcendence.Deep.CDGASh.Cx
public import OAI.NumberTheory.Transcendence.Deep.Lisse.Near
public import OAI.NumberTheory.Transcendence.Geo.Topos.Quotient
public import OAI.NumberTheory.Transcendence.Geo.Katz.Jet

/-! # The jet model on a sheaf or a coefficient diagram

See `Geo.Katz.Jet` for the CDGA construction. Here we give its functorial
version on sheaves and diagrams. In particular the termwise description is
valid on stalks and the proofs of quasi-isomorphism carry over directly.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace OAI.NumberTheory.Transcendence
namespace CDGASh
variable {S : Site} {T : Site} {U : Site}

structure JetData (A : CDGASh S) (B : CDGASh S) where
  π : A.Hom B
  w (p : S.pt) : (A.stalk p).Piece 1
  global : A.sheets.Global (fun p => w p)

namespace JetData
variable {A : CDGASh S} {B : CDGASh S}

variable (D : JetData A B)

def stalk (p : S.pt) : CDGA.JetData (A.stalk p) (B.stalk p) :=
  ⟨D.π.app p, D.w p⟩

def Good : Prop := ∀ p, (D.stalk p).Good

def Regular : Prop := ∀ p, (D.stalk p).Regular

variable {D : JetData A B}

lemma Regular.good (r : D.Regular) : D.Good := fun p => (r p).toGood

namespace Good
variable (g : D.Good)

lemma map_incl {i j : ℤ} (e : i+1=j) :
    (B.pieceSheets i).Map (A.pieceSheets j) (fun p => (g p).incl e) := by
  have h : (A.pieceSheets i).Map (B.pieceSheets i)
      (fun p => (D.stalk p).π.component i) := D.π.cxHom.map i
  apply h.of_surjective (fun p => (g p).surj i)
  simp only [CDGA.JetData.Good.incl_π]
  intro U s hs
  rw [pieceSheets_good] at *
  exact (D.global U).mul hs

def cx : CxSh S where
  stalk p := (g p).cx
  sheets i := (A.pieceSheets i).prod (B.pieceSheets i)
  additive i := {
    zero _ := ⟨Sheets.good_zero _ _, Sheets.good_zero _ _⟩
    add := fun _ _ _ hs ht => ⟨hs.1.add ht.1, hs.2.add ht.2⟩
    neg := fun _ _ hs => ⟨hs.1.neg, hs.2.neg⟩
  }
  d_map e := by
    intro U s hs
    exact ⟨(A.map_diff e hs.1).sub (g.map_incl e hs.2), B.map_diff e hs.2⟩

def p : g.cx.Hom B.cx where
  app t := (g t).p
  map i := by
    intro U s hs; exact D.π.cxHom.map i hs.1

def q : g.cx.Hom B.cx where
  app t := (g t).q
  map _ := by
    intro U s hs; exact hs.2

def unit : A.cx.Hom g.cx where
  app t := (g t).unit
  map _ := by
    intro U s hs; exact ⟨hs, Sheets.good_zero _ _⟩

lemma p_unit : g.p.comp g.unit = D.π.cxHom := rfl

lemma q_unit : g.q.comp g.unit = 0 := rfl

end Good

lemma Regular.qiso (r : D.Regular) : r.good.p.Qiso := fun t => (r t).qiso

variable {A' : CDGASh T} {B' : CDGASh T} {A'' : CDGASh U} {B'' : CDGASh U}
variable {D' : JetData A' B'} {D'' : JetData A'' B''}
variable {f : Geom T S} {f' : Geom U T}

def Comm (D : JetData A B) (D' : JetData A' B')
    (a : Map f A A') (b : Map f B B') : Prop :=
  ∀ t : T.pt, (D.stalk (f t)).Comm (D'.stalk t) (a.app t) (b.app t)

namespace Comm

lemma id (D : JetData A B) : D.Comm D (.id A) (.id B) :=
  fun _ => ⟨rfl, rfl⟩

variable {a : Map f A A'} {b : Map f B B'} {a' : Map f' A' A''} {b' : Map f' B' B''}

lemma comp (h' : D'.Comm D'' a' b') (h : D.Comm D' a b) :
    D.Comm D'' (a'.comp a) (b'.comp b) := by
  intro t
  constructor
  · change ((D''.stalk t).π.comp (a'.app t)).comp (a.app (f' t)) =
      (b'.app t).comp ((b.app (f' t)).comp (D.stalk _).π)
    rw [(h' t).comm, ← (h (f' t)).comm]
    rfl
  · change (a'.app t).f ((a.app (f' t)).f (D.stalk (f (f' t))).w) = _
    rw [(h (f' t)).w, (h' t).w]

def map (h : D.Comm D' a b) (g : D.Good) (g' : D'.Good) :
    g.cx.Arrow g'.cx where
  base := f
  app t := (h t).map (g _) (g' t)
  map i := by
    change (f.pullSheets ((A.pieceSheets i).prod (B.pieceSheets i))).Map _ _
    rw [Geom.pull_prod]
    intro V s hs
    exact ⟨a.map_piece i hs.1, b.map_piece i hs.2⟩

variable (g : D.Good) (g' : D'.Good) (g'' : D''.Good)

lemma map_id : (id D).map g g = .id _ := rfl

lemma map_comp (h' : D'.Comm D'' a' b') (h : D.Comm D' a b) :
    (h'.comp h).map g g'' = (h'.map g' g'').comp (h.map g g') := rfl

lemma map_congr {f₂ : Geom T S} {a₂ : Map f₂ A A'} {b₂ : Map f₂ B B'}
    (h : D.Comm D' a b) (h₂ : D.Comm D' a₂ b₂)
    (ea : a.arrow = a₂.arrow) (eb : b.arrow = b₂.arrow) :
    h.map g g' = h₂.map g g' := by
  obtain rfl : f = f₂ := congrArg Arrow.base ea
  obtain rfl := Map.arrow_injective ea
  obtain rfl := Map.arrow_injective eb
  rfl

lemma p_map (h : D.Comm D' a b) :
    g'.p.arrow.comp (h.map g g') = b.cx.comp g.p.arrow :=
  CxSh.Arrow.ext (show f.comp (.id T) = (Geom.id S).comp f by simp) fun t => heq_of_eq ((h t).p_map (g _) (g' t))

lemma q_map (h : D.Comm D' a b) :
    g'.q.arrow.comp (h.map g g') = b.cx.comp g.q.arrow :=
  CxSh.Arrow.ext (show f.comp (.id T) = (Geom.id S).comp f by simp) fun _ => .refl _

end Comm

end JetData
end CDGASh

namespace CDGACoeffs
variable {J : Type*} [Category* J] {S : Sites J} {T : Sites J}

structure JetData (A : CDGACoeffs S) (B : CDGACoeffs S) where
  π : A.Hom B
  w (i : J) (t : (S.obj i).pt) : ((A.obj i).stalk t).Piece 1
  global (i : J) : (A.obj i).sheets.Global (fun t => w i t)
  naturality {i j : J} (e : i ⟶ j) (t : (S.obj i).pt) :
    ((A.move e).app t).f (w j (S.map e t)) = w i t

namespace JetData
variable {A : CDGACoeffs S} {B : CDGACoeffs S}
variable (D : JetData A B)

def obj (i : J) : (A.obj i).JetData (B.obj i) :=
  ⟨D.π.app i, D.w i, D.global i⟩

lemma comm {i j : J} (e : i ⟶ j) :
    (D.obj j).Comm (D.obj i) (A.move e) (B.move e) :=
  fun t => ⟨(D.π.comm e t).symm, D.naturality e t⟩

def Good : Prop := ∀ i, (D.obj i).Good

def Regular : Prop := ∀ i, (D.obj i).Regular

variable {D}

lemma Regular.good (r : D.Regular) : D.Good := fun i => (r i).good

namespace Good
variable (g : D.Good)

/-- The jet complex. -/
def cx : Coeffs S where
  obj i := (g i).cx
  move e := ((D.comm e).map (g _) (g _)).hom
  move_id i := CDGASh.JetData.Comm.map_congr (g i) (g i)
    (D.comm (𝟙 i)) (.id _) (A.move_id _) (B.move_id _)
  move_comp e e' := CDGASh.JetData.Comm.map_congr (g _) (g _)
    (D.comm (e ≫ e')) ((D.comm e).comp (D.comm e'))
    (A.move_comp ..) (B.move_comp ..)

def p : g.cx.Hom B.cx where
  app i := (g i).p
  commute e t := ((D.comm e t).p_map (g _ _) (g _ t)).symm

def q : g.cx.Hom B.cx where
  app i := (g i).q
  commute _ _ := rfl

def unit : A.cx.Hom g.cx where
  app i := (g i).unit
  commute e t := Cx.Hom.ext fun k _ =>
    Prod.ext rfl (map_zero (((B.move e).app t).component k))

lemma p_unit : g.p.comp g.unit = D.π.cxHom := rfl

lemma q_unit : g.q.comp g.unit = 0 := rfl

end Good

lemma Regular.qiso (r : D.Regular) : r.good.p.Qiso :=
  fun i => (r i).qiso

variable {A' : CDGACoeffs T} {B' : CDGACoeffs T}
variable {f : T.Map S} {a : Map f A A'} {b : Map f B B'}

def Comm (D : JetData A B) (D' : JetData A' B')
    (a : Map f A A') (b : Map f B B') : Prop :=
  ∀ i : J, (D.obj i).Comm (D'.obj i) (a.app i) (b.app i)

namespace Comm
variable {D' : JetData A' B'}

def map (h : D.Comm D' a b) (g : D.Good) (g' : D'.Good) :
    g.cx.Arrow g'.cx where
  app i := (h i).map (g i) (g' i)
  naturality e := CDGASh.JetData.Comm.map_congr (g _) (g' _)
    ((D'.comm e).comp (h _)) ((h _).comp (D.comm e)) (a.naturality e) (b.naturality e)

variable (h : D.Comm D' a b) (g : D.Good) (g' : D'.Good)

lemma p_map : g'.p.arrow.comp (h.map g g') = b.cx.comp g.p.arrow :=
  Coeffs.Arrow.ext (funext fun i => (h i).p_map (g i) (g' i))

lemma q_map : g'.q.arrow.comp (h.map g g') = b.cx.comp g.q.arrow :=
  Coeffs.Arrow.ext (funext fun i => (h i).q_map (g i) (g' i))

end Comm

/-! ## Leibniz rule -/

variable {R : Type*} [CommRing R]

/-- Scalar function with derivative: a globally compatible lift, with
specified differential stalkwise. -/
structure Deriv (D : JetData A B) (c : B.ConstMap R) (r r' : R) where
  lift (i : J) (t : (S.obj i).pt) : ((A.obj i).stalk t).deg0
  global (i : J) : (A.obj i).sheets.Global (fun t => lift i t)
  naturality {i j : J} (e : i ⟶ j) (t : (S.obj i).pt) :
    ((A.move e).app t).f0 (lift j (S.map e t)) = lift i t
  stalk (i : J) (t : (S.obj i).pt) : ((D.obj i).stalk t).Deriv
    (lift i t) ((c.app i).app t r) ((c.app i).app t r')

namespace Deriv
variable {c : B.ConstMap R} {r r' : R}

def act (h : D.Deriv c r r') (g : D.Good) : g.cx.Hom g.cx :=
  letI := c.scalar
  let y := (B.cx.smulMap r).comp g.q + (B.cx.smulMap r').comp g.p
  { app i := {
      app t := (h.stalk i t).act (g i t)
      map k := by
        intro U s hs
        refine ⟨?_, (y.app i).map k hs⟩
        exact (h.global i U).mul ((A.obj i).map_piece_val k hs.1)
    }
    commute {i j} e t := Cx.Hom.ext fun k x => Prod.ext
      ((((A.move e).app t).component_smul k (h.lift j (S.map e t)) x.1).trans
        (congrArg (· • _) (h.naturality e t)))
      (y.commute_apply e t k x)
  }

variable (h : D.Deriv c r r') (g : D.Good)

lemma p_act :
    letI := c.scalar
    g.p.comp (h.act g) = (B.cx.smulMap r).comp g.p :=
  Coeffs.Hom.ext fun i => CxSh.Hom.ext fun t =>
    (h.stalk i t).p_act (g i t)

lemma q_act :
    letI := c.scalar
    g.q.comp (h.act g) = (B.cx.smulMap r).comp g.q + (B.cx.smulMap r').comp g.p := rfl

end Deriv

/-! ## Residue square -/

def Good.qsub (g : D.Good) (c : B.ConstMap R) (s : R) : g.cx.Hom B.cx :=
  letI := c.scalar
  g.q - (B.cx.smulMap s).comp g.p

namespace Deriv

variable {c : B.ConstMap R} {r r' s u : R}

lemma square_stalk (h : D.Deriv c r r') (g : D.Good)
    (e : r' = s * r - r * u) (i : J) (t : (S.obj i).pt) :
    letI := c.scalar
    (((B.cx.smulMap r).app i).app t).comp (((g.qsub c u).app i).app t) =
      (((g.qsub c s).app i).app t).comp (((h.act g).app i).app t) :=
  (h.stalk i t).qsub_square (g i t)
    (s := (c.app i).app t s) (r := (c.app i).app t u) (by rw [e, map_sub, map_mul, map_mul])

lemma square (h : D.Deriv c r r') (g : D.Good)
    (e : r' = s * r - r * u) :
    letI := c.scalar
    (B.cx.smulMap r).comp (g.qsub c u) = (g.qsub c s).comp (h.act g) :=
  Coeffs.Hom.ext fun i => CxSh.Hom.ext fun t => h.square_stalk g e i t

/-- On stalks the twisted absolute differential is exact modulo the lift of r. -/
def Exact (h : D.Deriv c r r') (s : R) : Prop :=
  ∀ i : J, ∀ t : (S.obj i).pt, ∃ v : ((A.obj i).stalk t).deg0,
    ((D.π.app i).app t).f0 v = (c.app i).app t s ∧
      ((A.obj i).stalk t).TwistExactMod ((D.w i t).val * v.val) (h.lift i t)

lemma qiso_square_stalk (h : D.Deriv c r r') (g : D.Good)
    (e : r' = s * r - r * u) (ex : h.Exact s) (i : J) (t : (S.obj i).pt) :
    (Cx.cone.map _ _ (h.square_stalk g e i t)).Qiso := by
  obtain ⟨v, hv, he⟩ := ex i t
  exact (h.stalk i t).qiso_square (g i t)
    (s := (c.app i).app t s) (r := (c.app i).app t u)
    (by rw [e, map_sub, map_mul, map_mul]) hv he

end Deriv
end JetData
end CDGACoeffs
end OAI.NumberTheory.Transcendence
