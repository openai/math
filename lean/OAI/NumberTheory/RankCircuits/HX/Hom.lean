/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.Graph

/-!
# Morphisms

These are precisely the additive relations which at the finest
observation are functional (total and single-valued). They are
then functional at every observation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {X Y Z : C.Obj}

structure Hom (X Y : C.Obj) where
  graph : (X ×ₕ Y).Sub
  isGraph : graph.IsGraph ⊤

scoped infixr:25 " ⟶ₕ " => Hom

open Obj

namespace Hom

theorem graph_injective : Function.Injective (@graph G kx C X Y) := by
  intro ⟨r,_⟩ ⟨t,_⟩ h
  change r = t at h
  subst t; rfl

@[simp] theorem graph_inj {f g : X ⟶ₕ Y} : f.graph = g.graph ↔ f = g :=
  graph_injective.eq_iff

instance : Law (X ⟶ₕ Y) C.zoneSpace := Law.pull graph

instance : AllLegal (X ⟶ₕ Y) := ⟨fun f => legal_all f.graph⟩

@[legal] theorem legal_mk : Legal (@Hom.mk G kx C) := by
  legal_intro I X hX Y hY R hR h hh
  exact hR

@[legal] theorem legal_graph : Legal (@graph G kx C) := by
  legal_intro I X hX Y hY f hf
  exact hf

def apply (f : X ⟶ₕ Y) {s} (x : X.El s) : Y.El s := (f.isGraph.atObs s).run x

instance : CoeFun (X ⟶ₕ Y) (fun _ => ∀ {s}, X.El s → Y.El s) := ⟨apply⟩

@[legal] theorem legal_apply : Legal (fun (X Y : C.Obj) (f : X ⟶ₕ Y) (x : X.El s) => f x) := by
  unfold apply; legal

theorem pair_mem_graph {x : X.El s} {y : Y.El s} {f : X ⟶ₕ Y} :
    x.pair y ∈ₕ f.graph ↔ f x = y := (f.isGraph.atObs s).mem_iff

@[simp] theorem mem_graph {z : (X ×ₕ Y).El s} {f : X ⟶ₕ Y} :
    z ∈ₕ f.graph ↔ f z.fst = z.snd := by rw [← pair_mem_graph, El.eta]

@[ext] theorem ext {f g : X ⟶ₕ Y} (h : ∀ x : X.El ⊤, f x = g x) : f = g :=
  graph_injective (Sub.ext fun z => by simp [h])

theorem congr {f g : X ⟶ₕ Y} (h : f = g) (x : X.El s) : f x = g x := by rw [h]

@[simp] theorem apply_zero (f : X ⟶ₕ Y) : f (0 : X.El s) = 0 := Sub.IsGraph.run_zero _
@[simp] theorem apply_add (f : X ⟶ₕ Y) (x y : X.El s) : f (x+y) = f x + f y :=
  Sub.IsGraph.run_add _ _ _
@[simp] theorem apply_neg (f : X ⟶ₕ Y) (x : X.El s) : f (-x) = -f x :=
  Sub.IsGraph.run_neg _ _
@[simp] theorem apply_sub (f : X ⟶ₕ Y) (x y : X.El s) : f (x-y) = f x - f y :=
  Sub.IsGraph.run_sub _ _ _

end Hom

def Obj.Sub.toHom (R : (X ×ₕ Y).Sub) (h : R.IsGraph ⊤) : X ⟶ₕ Y := ⟨R,h⟩

@[legal] theorem Obj.Sub.legal_toHom : Legal (@toHom G kx C) := Hom.legal_mk

@[simp] theorem Obj.Sub.graph_toHom (R : (X ×ₕ Y).Sub) (h : R.IsGraph ⊤) :
    (R.toHom h).graph = R := rfl

theorem Obj.Sub.toHom_apply {R : (X ×ₕ Y).Sub} {h : R.IsGraph ⊤}
    {x : X.El s} {y : Y.El s} : R.toHom h x = y ↔ x.pair y ∈ₕ R := Hom.pair_mem_graph.symm

namespace Hom

def comp (g : Y ⟶ₕ Z) (f : X ⟶ₕ Y) : X ⟶ₕ Z where
  graph := g.graph.after f.graph
  isGraph := Sub.isGraph_of_iff (fun x => g (f x)) (by simp [hx_mem])

def pair (f : X ⟶ₕ Y) (g : X ⟶ₕ Z) : X ⟶ₕ Y ×ₕ Z where
  graph := f.graph.pair g.graph
  isGraph := Sub.isGraph_of_iff (fun x => (f x).pair (g x)) (by simp [El.ext_iff])

@[legal] theorem legal_comp : Legal (@comp G kx C) := by unfold comp; legal
@[legal] theorem legal_pair : Legal (@pair G kx C) := by unfold pair; legal

@[simp] theorem comp_apply (g : Y ⟶ₕ Z) (f : X ⟶ₕ Y) (x : X.El s) :
    g.comp f x = g (f x) := by
  rw [← pair_mem_graph]; simp [comp,hx_mem]

@[simp] theorem pair_apply (f : X ⟶ₕ Y) (g : X ⟶ₕ Z) (x : X.El s) :
    f.pair g x = (f x).pair (g x) := by rw [← pair_mem_graph]; simp [pair]

end Hom

namespace Descends

variable {f : kx.Arr X.wire Y.wire} (h : Descends X Y f)

/-- The map induced from a wire map on the quotient. -/
def hom : X ⟶ₕ Y where
  graph := ((id X).pair h).push ⊤
  isGraph := Sub.isGraph_of_iff h.act (by simp [hx_mem,pair_act (id X) h])

@[legal] theorem legal_hom : Legal (@hom G kx C) := by unfold hom; legal

theorem hom_apply (x : X.El s) : h.hom x = h.act x := by
  rw [← Hom.pair_mem_graph]
  simp [hom,hx_mem,pair_act (id X) h]

@[simp] theorem hom_view (p : C.Pin s X.wire) (hp : p ∈ₕ X.num) :
    h.hom (X.view p hp) = Y.view (C.act f p) (h.num hp) := by rw [hom_apply,act_view]

end Descends

namespace Hom

def id (X : C.Obj) : X ⟶ₕ X := (Descends.id X).hom
def fst (X Y : C.Obj) : X ×ₕ Y ⟶ₕ X := (Descends.fst X Y).hom
def snd (X Y : C.Obj) : X ×ₕ Y ⟶ₕ Y := (Descends.snd X Y).hom
def inl (X Y : C.Obj) : X ⟶ₕ X ×ₕ Y := (Descends.inl X Y).hom
def inr (X Y : C.Obj) : Y ⟶ₕ X ×ₕ Y := (Descends.inr X Y).hom
def swap (X Y : C.Obj) : X ×ₕ Y ⟶ₕ Y ×ₕ X := (snd ..).pair (fst ..)

@[legal] theorem legal_id : Legal (@id G kx C) := by unfold id; legal
@[legal] theorem legal_fst : Legal (@fst G kx C) := by unfold fst; legal
@[legal] theorem legal_snd : Legal (@snd G kx C) := by unfold snd; legal
@[legal] theorem legal_inl : Legal (@inl G kx C) := by unfold inl; legal
@[legal] theorem legal_inr : Legal (@inr G kx C) := by unfold inr; legal
@[legal] theorem legal_swap : Legal (@swap G kx C) := by unfold swap; legal

variable (x : X.El s) (y : Y.El s) (z : (X ×ₕ Y).El s)

@[simp] theorem id_apply : id X x = x := by simp [id,Descends.hom_apply]
@[simp] theorem fst_apply : fst X Y z = z.fst := by simp [fst,Descends.hom_apply]
@[simp] theorem snd_apply : snd X Y z = z.snd := by simp [snd,Descends.hom_apply]
@[simp] theorem inl_apply : inl X Y x = x.pair 0 := by simp [inl,Descends.hom_apply]
@[simp] theorem inr_apply : inr X Y y = El.pair 0 y := by simp [inr,Descends.hom_apply]
@[simp] theorem swap_apply : swap X Y z = z.snd.pair z.fst := by simp [swap]

def plus (X : C.Obj) : X ×ₕ X ⟶ₕ X :=
  ((Descends.fst X X).add (Descends.snd ..)).hom

@[legal] theorem legal_plus : Legal (@plus G kx C) := by unfold plus; legal

@[simp] theorem plus_apply (z : (X ×ₕ X).El s) :
    plus X z = z.fst + z.snd := by
  induction z using El.ind; simp [plus]

instance : Zero (X ⟶ₕ Y) := ⟨(Descends.zero X Y).hom⟩
instance : Add (X ⟶ₕ Y) := ⟨fun f g => (plus Y).comp (f.pair g)⟩
instance : Neg (X ⟶ₕ Y) := ⟨fun f => f.comp ((Descends.id X).neg.hom)⟩

@[simp] theorem zero_apply : (0 : X ⟶ₕ Y) x = 0 := by
  induction x using El.ind
  change (Descends.zero X Y).hom _ = _
  simp

@[simp] theorem add_apply (f g : X ⟶ₕ Y) (x : X.El s) :
    (f + g) x = f x + g x := by change (plus Y).comp _ x = _; simp

@[simp] theorem neg_apply (f : X ⟶ₕ Y) (x : X.El s) : (-f) x = -f x := by
  change f.comp _ x = _
  rw [comp_apply, ← apply_neg]
  congr 1
  induction x using El.ind; simp

instance : AddCommGroup (X ⟶ₕ Y) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := ext fun _ => by simp [add_assoc]
  zero_add _ := ext fun _ => by simp
  add_zero _ := ext fun _ => by simp
  neg_add_cancel _ := ext fun _ => by simp
  add_comm _ _ := ext fun _ => by simp [add_comm]

@[simp] theorem sub_apply (f g : X ⟶ₕ Y) (x : X.El s) :
    (f - g) x = f x - g x := by simp [sub_eq_add_neg]

@[legal] theorem legal_zero : Legal (fun X Y : C.Obj => (0 : X ⟶ₕ Y)) := by legal
@[legal] theorem legal_add : Legal (fun (X Y : C.Obj) (f g : X ⟶ₕ Y) => f+g) := by legal
@[legal] theorem legal_neg : Legal (fun (X Y : C.Obj) (f : X ⟶ₕ Y) => -f) := by legal
@[legal] theorem legal_sub : Legal (fun (X Y : C.Obj) (f g : X ⟶ₕ Y) => f-g) := by
  simp only [sub_eq_add_neg]; legal

variable {W : C.Obj}

def prod (f : X ⟶ₕ Y) (g : Z ⟶ₕ W) : X ×ₕ Z ⟶ₕ Y ×ₕ W :=
  (f.comp (fst ..)).pair (g.comp (snd ..))

def copair (f : X ⟶ₕ Z) (g : Y ⟶ₕ Z) : X ×ₕ Y ⟶ₕ Z :=
  f.comp (fst ..) + g.comp (snd ..)

@[legal] theorem legal_prod : Legal (@prod G kx C) := by unfold prod; legal
@[legal] theorem legal_copair : Legal (@copair G kx C) := by unfold copair; legal

@[simp] theorem prod_apply (f : X ⟶ₕ Y) (g : Z ⟶ₕ W) (z : (X ×ₕ Z).El s) :
    f.prod g z = (f z.fst).pair (g z.snd) := by simp [prod]

@[simp] theorem copair_apply (f : X ⟶ₕ Z) (g : Y ⟶ₕ Z) (z : (X ×ₕ Y).El s) :
    f.copair g z = f z.fst + g z.snd := by simp [copair]

@[simp] theorem id_comp (f : X ⟶ₕ Y) : (id Y).comp f = f := by ext; simp
@[simp] theorem comp_id (f : X ⟶ₕ Y) : f.comp (id X) = f := by ext; simp

theorem comp_assoc (h : Z ⟶ₕ W) (g : Y ⟶ₕ Z) (f : X ⟶ₕ Y) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext; simp

end Hom
end OAI.NumberTheory.RankCircuits.HX
