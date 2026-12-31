module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Backstage
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Theater.Train
public import OAI.NumberTheory.Langlands.ShowroomReverse
public import OAI.NumberTheory.Langlands.Cloud.Spree.SpreeOp
import OAI.NumberTheory.Langlands.Propagation
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Reindex

/-! # Backwards Wash -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands
open scoped Ac WindowOp
open ArithmeticShtukas Showroom Low

variable [Wires.ExtensionKit.{0,0}]

namespace Low.Door.Wash

variable {A B : Cloud} [A.Central] [B.Central] {S : Stage A} {R : Stage B}
  {F : TFun A.N B.N} (w : Door.Wash S.door R.door F)
  (s : S.Back) (r : R.Back)

def CoCover : Prop :=
  ∀ {d X} (p : Sb (A.W.eval d X)),
    ∃ f : Mor (A.W.eval d X) (A.W.eval d X), f.ker = p ∧ w.s.Covers d f

def op (h : w.CoCover) :
    Door.Wash s.minus.door r.minus.door F.op where
  s := w.s.op w.scalar
  one := w.one
  scalar := w.scalar.op
  whisk Y := (w.whisk Y.unop).op w.scalar
  free {d X} p := by
    change A.N.op at X
    change Sb (A.W.eval d X.unop).op at p
    erw [← Sb.op_unop p,Cloud.Spree.op_sp_op,oppSupport,oppSupport]
    exact fun hp => w.free hp
  cover {d X} p := by
    change A.N.op at X
    change Sb (A.W.eval d X.unop).op at p
    obtain ⟨f,e,k⟩ := h p.unop
    refine ⟨f.op, ?_, (Cloud.Spree.op_covers_op_iff w.scalar).mpr k⟩
    erw [← Sb.op_ker,e,Sb.op_unop]

lemma op_wash {d} {hd : 0 < d} {X} {u : S.Cut d X} (h : w.CoCover) (hu : S.door.On hd u) :
    (w.op s r h).wash hd (X := X.op) u.op = (w.wash hd u).op :=
  (((w.op s r h).pair ((s.pair hd u _).mpr hu.pair)).eq
    ((r.pair hd _ _).mpr (w.pair hu.pair))).mp (Cloud.Spree.op_sp_op w.scalar _)

end Low.Door.Wash

namespace ArithmeticShtukas.Showroom

open Display

variable [Serre.Available.{0}] [Brew] [Blend]
  {I J M : Type} {B : Cloud} [B.Central] {D : DiskChart}
  {V : UFrame M} {S : Slots B D V} {a : Band D}
  {U : UFrame I} {P : Pod B D} {W : UFrame J} {L : Slide S a}
  {R : Stage B}

namespace Scene.Back

variable {Dpy : Rig S a U} {T : Scene Dpy R} (k : T.Back)

lemma ep_co (T : Scene Dpy R) (h : Dpy.Holds P) (z : a.Ends I) :
    (T.ep h z).CoCover := by
  intro d X p
  obtain ⟨f,hf,hz⟩ := h.cogenerator _ _ p
  exact ⟨f,hf,hz z⟩

def ep (h : Dpy.Holds P) (z : a.Ends I) :
    Door.Wash k.act.minus.door k.ends.minus.door (.id _) :=
  (T.ep h z).op _ _ (ep_co T h z)

def static (h : Dpy.Holds P) :
    Door.Tunnel k.ends.minus.door k.act.minus.door :=
  (T.static h).op _ _

variable (h : Dpy.Holds P) (z : a.Ends I)

lemma ep_op {d} {hd : 0 < d} {X} {u : T.act.Cut d X}
    (hu : T.act.door.On hd u) :
    (k.ep h z).wash hd (X := X.op) u.op = ((T.ep h z).wash hd u).op := by
  exact Door.Wash.op_wash _ _ _ (ep_co T h z) hu

lemma static_op {d} (hd : 0 < d) {X} (u : T.ends.Cut d X) :
    (k.static h).wash hd (X := X.op) u.op = ((T.static h).wash hd u).op := by
  exact (T.static h).op_wash _ _ (T.full_ends hd _)

end Scene.Back

namespace Theater.Back

variable [U.CI] [W.CI] {T : Theater L R} (k : T.Back)

def incl (h : L.Valid P) (r : W.Reindex U) :
    Door.Tunnel (k.scene U).act.minus.door (k.scene W).act.minus.door :=
  (T.incl h r).op _ _

def brook (r : W.Reindex U) :
    Door.Tunnel (k.scene U).ends.minus.door (k.scene W).ends.minus.door :=
  (T.brook r).op _ _

lemma train_co (T : Theater L R) (h : L.Valid P) (r : W.Reindex U) (z : a.Ends J) :
    (T.train h r z).CoCover := by
  intro d X p
  obtain ⟨f,hf,k⟩ := (h.holds U).cogenerator _ _ p
  exact ⟨f,hf,(h.receives_reindex r z).covers k⟩

def train (h : L.Valid P) (r : W.Reindex U) (z : a.Ends J) :
    Door.Wash (k.scene U).act.minus.door (k.scene W).ends.minus.door (L.incl r).F.op :=
  (T.train h r z).op _ _ (train_co T h r z)

variable (h : L.Valid P) (r : W.Reindex U) (z : a.Ends J)

lemma incl_op {d} {hd : 0 < d} {X} {u : (T.scene U).act.Cut d X}
    (hu : (T.scene U).act.door.On hd u) :
    (k.incl h r).wash hd (X := X.op) u.op = ((T.incl h r).wash hd u).op := by
  exact (T.incl h r).op_wash _ _ hu

lemma brook_op {d} (hd : 0 < d) {X} (u : (T.scene U).ends.Cut d X) :
    (k.brook r).wash hd (X := X.op) u.op = ((T.brook r).wash hd u).op := by
  exact (T.brook r).op_wash _ _ ((T.scene U).full_ends hd _)

lemma train_op {d} {hd : 0 < d} {X} {u : (T.scene U).act.Cut d X}
    (hu : (T.scene U).act.door.On hd u) :
    (k.train h r z).wash hd (X := X.op) u.op = ((T.train h r z).wash hd u).op := by
  exact Door.Wash.op_wash _ _ _ (train_co T h r z) hu

end Theater.Back
end ArithmeticShtukas.Showroom
end OAI.NumberTheory.Langlands
