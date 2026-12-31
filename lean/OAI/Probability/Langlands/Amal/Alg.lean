module

public import OAI.NumberTheory.Langlands.Ac
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Slot algebra

Monoid algebra with coefficients in an additive category A. An arrow of
`Alg E A`, between objects wrapped from A, is a finite sum of pairs of
an element of E with a coefficient arrow. Canonical type for such arrows:
`Arr E X Y` where X,Y are in A.
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Amal

open NumberTheory.Langlands

open scoped Ac

variable {E D : Type} {A : Ac.{0}} {X Y Z W : A}

namespace Alg

-- Low-level helpers for the category constructor.

section

variable {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
variable (g : E → D → M → N → P)
  (hl : ∀ e d x y z, g e d (x+y) z = g e d x z + g e d y z)
  (hr : ∀ e d x y z, g e d x (y+z) = g e d x y + g e d x z)

include hl hr

@[no_expose] def liftPair : (E →₀ M) →+ (D →₀ N) →+ P :=
  Finsupp.liftAddHom fun e => AddMonoidHom.mk'
    (fun x => Finsupp.liftAddHom fun d => AddMonoidHom.mk' (g e d x) (hr e d x))
    (fun x y => by
      rw [← map_add]
      congr 1
      ext d z
      exact hl e d x y z)

theorem liftPair_single (e d x y) :
    liftPair g hl hr (.single e x) (.single d y) = g e d x y := by
  rw [liftPair, Finsupp.liftAddHom_apply_single]
  exact Finsupp.liftAddHom_apply_single (fun d => AddMonoidHom.mk' (g e d x) (hr e d x)) d y

end

variable [Monoid E]

def conv : (E →₀ Mor X Y) →+ (E →₀ Mor Y Z) →+ (E →₀ Mor X Z) :=
  liftPair (fun e d f g => .single (e*d) (f ≫ₐ g))
    (by intros; simp only [Mor.add_seq, Finsupp.single_add])
    (by intros; simp only [Mor.seq_add, Finsupp.single_add])

theorem conv_single (e d : E) (f : Mor X Y) (g : Mor Y Z) :
    conv (.single e f) (.single d g) = .single (e*d) (f ≫ₐ g) :=
  by rw [conv, liftPair_single]

@[elab_as_elim] theorem indRaw {p : (E →₀ Mor X Y) → Prop}
    (single : ∀ e a, p (.single e a))
    (add : ∀ f g, p f → p g → p (f+g))
    (f) : p f := by
  induction f using Finsupp.induction with
  | zero => simpa using single 1 0
  | single_add e a f _ _ h => exact add _ _ (single e a) h

theorem conv_assoc (f : E →₀ Mor X Y) (g : E →₀ Mor Y Z) (h : E →₀ Mor Z W) :
    conv (conv f g) h = conv f (conv g h) := by
  induction f using indRaw with
  | add => simp [*]
  | single =>
    induction g using indRaw with
    | add => simp [*]
    | single =>
      induction h using indRaw with
      | add => simp [*]
      | single => simp [conv_single, mul_assoc]

structure Wrap (A : Ac.{0}) where
  val : A

end Alg

open Alg in
def Alg (E : Type) [Monoid E] (A : Ac.{0}) : Ac.{0} where
  Carrier := Wrap A
  Hom X Y := E →₀ Mor X.val Y.val
  id X := .single 1 (aid X.val)
  seq f g := conv f g
  id_seq f := by induction f using indRaw <;> simp [conv_single, *]
  seq_id f := by induction f using indRaw <;> simp [conv_single, *]
  seq_assoc := conv_assoc
  add_seq _ _ _ := by simp
  seq_add _ _ _ := by simp
  zero := ⟨0⟩
  id_zero := by simp [Mor.aid_zero]
  plus X Y := ⟨bip X.val Y.val⟩
  fst := .single 1 bip.fst
  snd := .single 1 bip.snd
  inl := .single 1 bip.inl
  inr := .single 1 bip.inr
  inl_fst _ _ := by simp [conv_single]
  inl_snd _ _ := by simp [conv_single]
  inr_fst _ _ := by simp [conv_single]
  inr_snd _ _ := by simp [conv_single]
  total _ _ := by simp [conv_single, ← Finsupp.single_add]

variable [Monoid E]

@[instance_reducible] def Alg.obj (E : Type) [Monoid E] (X : A) : Alg E A := ⟨X⟩

@[instance_reducible] def Alg.base (X : Alg E A) : A := Wrap.val X

abbrev Arr (E : Type) [Monoid E] (X Y : A) := Mor (Alg.obj E X) (Alg.obj E Y)

namespace Alg

def atom (e : E) (a : Mor X Y) : Arr E X Y := Finsupp.single e a

@[simp] theorem atom_zero (e : E) : atom e (0 : Mor X Y) = 0 := Finsupp.single_zero _

theorem atom_add (e : E) (a b : Mor X Y) : atom e (a + b) = atom e a + atom e b :=
  Finsupp.single_add e a b

theorem aid_eq (X : A) : aid (obj E X) = atom 1 (aid X) := rfl

@[simp] theorem atom_seq (e d : E) (a : Mor X Y) (b : Mor Y Z) :
    atom e a ≫ₐ atom d b = atom (e*d) (a ≫ₐ b) :=
  conv_single _ _ _ _

@[elab_as_elim] theorem ind {p : Arr E X Y → Prop}
    (atom : ∀ e a, p (Alg.atom e a))
    (add : ∀ f g, p f → p g → p (f+g))
    (f) : p f :=
  indRaw (p := p) atom add f

/-- Work with explicit `X Y : A` and `f : Arr E X Y`, not arbitrary
objects in Alg (avoids transparency issues for the object η-rule).
Use `cases U using objInd` to reduce to that case. -/
@[elab_as_elim] theorem objInd {p : (Alg E A) → Prop}
    (obj : ∀ X, p (Alg.obj E X)) (U) : p U :=
  obj (base U)

def shake (p : Eˣ) (X : A) : IsoA (obj E X) (obj E X) :=
  ⟨atom p.val (aid X), atom p⁻¹.val (aid X), by simp [aid_eq], by simp [aid_eq]⟩

@[simp] theorem shake_hom (p : Eˣ) (X : A) : (shake p X).hom = atom p.val (aid X) := rfl

@[instance_reducible] def coeff (E : Type) [Monoid E] (A : Ac.{0}) :
    AF A (Alg E A) where
  obj := obj E
  map := atom 1
  map_add := atom_add 1
  map_aid _ := rfl
  map_seq _ _ := by simp

theorem coeff_map (a : Mor X Y) : (coeff E A).map a = atom 1 a := rfl

section
variable {P : Type} [AddCommGroup P]
variable (g : E → Mor X Y → P)
  (hg : ∀ e a b, g e (a+b) = g e a + g e b)

include hg

@[no_expose] def lift : Arr E X Y →+ P :=
  Finsupp.liftAddHom (fun e => AddMonoidHom.mk' (g e) (hg e))

@[simp] theorem lift_atom (e a) : lift g hg (atom e a) = g e a :=
  Finsupp.liftAddHom_apply_single (fun e => AddMonoidHom.mk' (g e) (hg e)) e a

end

section
variable {B : Ac.{0}} (F : A → B)
  (g : ∀ {X Y}, E → Mor X Y → Mor (F X) (F Y))
  (hadd : ∀ X Y e (a b : Mor X Y), g e (a + b) = g e a + g e b)
  (hid : ∀ X, g 1 (aid X) = aid _)
  (hseq : ∀ X Y Z e d (a : Mor X Y) (b : Mor Y Z),
    g (e*d) (a ≫ₐ b) = g e a ≫ₐ g d b)

include hadd hid hseq

@[instance_reducible] def functor : AF (Alg E A) B where
  obj U := F (base U)
  map {U V} f := lift (@g (base U) (base V)) (hadd _ _) f
  map_aid U := (lift_atom (@g (base U) (base U)) (hadd _ _) 1 (aid (base U))).trans (hid _)
  map_add {U V} := map_add (lift (@g (base U) (base V)) (hadd _ _))
  map_seq {U V W} f h := by
    cases U using objInd; cases V using objInd; cases W using objInd
    induction f using ind with
    | add => simp [Mor.add_seq, *]
    | atom =>
      induction h using ind with
      | add => simp [Mor.seq_add, *]
      | atom => simp [hseq]

@[simp] theorem functor_atom (e : E) (a : Mor X Y) :
    (functor F g hadd hid hseq).map (atom e a) = g e a :=
  lift_atom g (hadd _ _) e a

end

variable [Monoid D]

@[instance_reducible] def pushAF (A : Ac.{0}) (u : E →* D) : AF (Alg E A) (Alg D A) :=
  functor (obj D) (fun e => atom (u e)) (fun _ _ _ => atom_add _)
    (fun X => by simp [aid_eq]) (by simp)

def push (u : E →* D) (f : Arr E X Y) : Arr D X Y := (pushAF A u).map f

theorem pushAF_map (u : E →* D) (f : Arr E X Y) :
    (pushAF A u).map f = push u f := rfl

@[simp] theorem push_atom (u : E →* D) (e) (a : Mor X Y) :
    push u (atom e a) = atom (u e) a := by
  unfold push pushAF
  rw [functor_atom]

@[simp] theorem push_add (u : E →* D) (f g : Arr E X Y) :
    push u (f+g) = push u f + push u g := (pushAF A u).map_add f g

@[simp] theorem push_seq (u : E →* D) (f : Arr E X Y) (g : Arr E Y Z) :
    push u (f ≫ₐ g) = push u f ≫ₐ push u g := (pushAF A u).map_seq f g

@[simp] theorem push_aid (u : E →* D) (X : A) :
    push u (aid (obj E X)) = aid (obj D X) := (pushAF A u).map_aid _

theorem push_push {G : Type} [Monoid G] (u : E →* D) (v : D →* G) (f : Arr E X Y) :
    push v (push u f) = push (v.comp u) f := by
  induction f using ind <;> simp [*]


@[simp] theorem push_id (f : Arr E X Y) : push (.id _) f = f := by
  induction f using ind <;> simp [*]

end Alg

end OAI.Probability.Langlands.Amal
