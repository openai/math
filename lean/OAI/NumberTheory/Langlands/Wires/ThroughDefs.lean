module

public import OAI.NumberTheory.Langlands.Length.ProfileDefs
public import OAI.NumberTheory.Langlands.AcBasic
public import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# Through windows on wires

Common infrastructure for probe windows, including the diagonal specialization of
Paper 5. See there for construction(s); here we focus on the abstract setting
(projectivity, small loss, shift, ...).

* `Wires N C`: sending wires to modules at all widths.
* `W.int`: additive category with wires as objects but through (= integral)
  matrices as morphisms. Use `W.Mat X Y` for matrices and `W.coeff f d` to
  evaluate them.
* `W.Rich`: enough ranks, all modules covered, and neutral projection principle
  for profile lengths.

This file: definitions.
-/

@[expose] public section

noncomputable section

universe u

namespace OAI.NumberTheory.Langlands

open scoped Ac

/-- Wire windows in an abelian category of torsion modules.

Widths are real numbers (negative clamped). Depth is assumed balanced for
the length; length of a wire is linear in width. Restriction between widths
is the quotient by the corresponding depth. -/
structure Wires (N C : Ac.{u}) [Abel C] [Depths C] [Measured C] where
  rank : N → ℝ
  eval : ℝ → AF N C
  down {d e : ℝ} (h : e ≤ d) (X : N) : Mor (eval d X) (eval e X)
  down_refl (d : ℝ) (X : N) : down (d := d) le_rfl X = aid (eval d X)
  down_seq {d e a : ℝ} (h : e ≤ d) (ha : a ≤ e) (X : N) :
    down h X ≫ₐ down ha X = down (ha.trans h) X
  down_nat {d e : ℝ} (h : e ≤ d) {X Y : N} (f : Mor X Y) :
    (eval d).map f ≫ₐ down h Y = down h X ≫ₐ (eval e).map f
  down_epic {d e : ℝ} (h : e ≤ d) (X : N) : (down h X).Epic
  down_ker {d e : ℝ} (h : e ≤ d) (X : N) : (down h X).ker = Depths.D e (eval d X)
  len_eval (d : ℝ) (X : N) : len C (eval d X) = max d 0 * rank X
  balanced : (len C).Balanced

namespace Wires

variable {N C : Ac.{u}} [Abel C] [Depths C] [Measured C]
variable (W : Wires N C) {X Y Z : N}

/-- Compatibility of a system of maps at all widths. -/
def Compatible (f : ∀ d, Mor (W.eval d X) (W.eval d Y)) : Prop :=
  ∀ ⦃d e : ℝ⦄ (h : e ≤ d), f d ≫ₐ W.down h Y = W.down h X ≫ₐ f e

namespace Impl

def arr (X Y : N) : AddSubgroup (∀ d, Mor (W.eval d X) (W.eval d Y)) where
  carrier := {f | W.Compatible f}
  zero_mem' := fun d e h => by simp only [Pi.zero_apply, Mor.zero_seq, Mor.seq_zero]
  add_mem' {f g} hf hg := by
    intro d e h
    rw [Pi.add_apply, Pi.add_apply, Mor.add_seq, Mor.seq_add, hf h, hg h]
  neg_mem' {f} hf := by
    intro d e h
    rw [Pi.neg_apply, Pi.neg_apply, Mor.neg_seq, Mor.seq_neg, hf h]

def identity (X : N) : arr W X X :=
  ⟨fun _ => aid _, fun _ _ _ => by rw [Mor.aid_seq, Mor.seq_aid]⟩

def seq (f : arr W X Y) (g : arr W Y Z) : arr W X Z :=
  ⟨fun d => f.val d ≫ₐ g.val d, fun d e h => by
    rw [Mor.seq_assoc, g.2 h, ← Mor.seq_assoc, f.2 h, Mor.seq_assoc]⟩

def promote (f : Mor X Y) : arr W X Y :=
  ⟨fun d => (W.eval d).map f, fun _ _ h => W.down_nat h f⟩

theorem promote_aid (X : N) : promote W (aid X) = identity W X :=
  Subtype.ext (funext (fun _ => AF.map_aid _ _))

theorem promote_zero (X Y : N) : promote W (0 : Mor X Y) = 0 :=
  Subtype.ext (funext (fun _ => AF.map_zero _ _ _))

theorem promote_seq (f : Mor X Y) (g : Mor Y Z) :
    promote W (f ≫ₐ g) = seq W (promote W f) (promote W g) :=
  Subtype.ext (funext (fun _ => AF.map_seq _ _ _))

theorem promote_add (f g : Mor X Y) :
    promote W (f + g) = promote W f + promote W g :=
  Subtype.ext (funext (fun _ => AF.map_add _ _ _))

end Impl

open Impl in
/-- The category of through matrices. -/
def int : Ac where
  Carrier := N
  Hom X Y := arr W X Y
  id := identity W
  seq := seq W
  id_seq _ := Subtype.ext (funext (fun _ => Mor.aid_seq _))
  seq_id _ := Subtype.ext (funext (fun _ => Mor.seq_aid _))
  seq_assoc _ _ _ := Subtype.ext (funext (fun _ => Mor.seq_assoc _ _ _))
  add_seq _ _ _ := Subtype.ext (funext (fun _ => Mor.add_seq _ _ _))
  seq_add _ _ _ := Subtype.ext (funext (fun _ => Mor.seq_add _ _ _))
  zero := 0
  id_zero := by rw [← promote_aid, Mor.aid_zero, promote_zero]
  plus := bip
  fst := promote W bip.fst
  snd := promote W bip.snd
  inl := promote W bip.inl
  inr := promote W bip.inr
  inl_fst _ _ := by rw [← promote_seq, bip.inl_fst, promote_aid]
  inl_snd _ _ := by rw [← promote_seq, bip.inl_snd, promote_zero]
  inr_fst _ _ := by rw [← promote_seq, bip.inr_fst, promote_zero]
  inr_snd _ _ := by rw [← promote_seq, bip.inr_snd, promote_aid]
  total _ _ := by rw [← promote_seq, ← promote_seq, ← promote_add, bip.total, promote_aid]

/-- The inclusion on objects (definitional identity). -/
def wire : AF N W.int where
  obj X := X
  map := Impl.promote W
  map_aid := Impl.promote_aid W
  map_seq := Impl.promote_seq W
  map_add := Impl.promote_add W

/-- Through matrices from wire `X` to wire `Y`. -/
abbrev Mat (X Y : N) := Mor (W.wire X) (W.wire Y)

/-- Coefficient (component) of a through matrix. -/
def coeff (f : W.Mat X Y) (d : ℝ) : Mor (W.eval d X) (W.eval d Y) :=
  (show Impl.arr W X Y from f).val d

theorem coeff_compatible (f : W.Mat X Y) : W.Compatible (W.coeff f) :=
  (show Impl.arr W X Y from f).property

theorem coeff_down (f : W.Mat X Y) {d e : ℝ} (h : e ≤ d) :
    W.coeff f d ≫ₐ W.down h Y = W.down h X ≫ₐ W.coeff f e :=
  W.coeff_compatible f h

theorem coeff_ext {f g : W.Mat X Y} (h : ∀ d, W.coeff f d = W.coeff g d) : f = g :=
  Subtype.ext (funext h)

/-- Assemble compatible maps. -/
def mkMat (f : ∀ d, Mor (W.eval d X) (W.eval d Y)) (h : W.Compatible f) : W.Mat X Y :=
  ⟨f, h⟩

@[simp] theorem coeff_mkMat (f : ∀ d, Mor (W.eval d X) (W.eval d Y)) (h) (d) :
    W.coeff (W.mkMat f h) d = f d := rfl

@[simp] theorem coeff_aid (X : N) (d) :
    W.coeff (aid (W.wire X)) d = aid (W.eval d X) := rfl

@[simp] theorem coeff_seq (f : W.Mat X Y) (g : W.Mat Y Z) (d) :
    W.coeff (f ≫ₐ g) d = W.coeff f d ≫ₐ W.coeff g d := rfl

@[simp] theorem coeff_add (f g : W.Mat X Y) (d) :
    W.coeff (f + g) d = W.coeff f d + W.coeff g d := rfl

@[simp] theorem coeff_zero (X Y : N) (d) : W.coeff (0 : W.Mat X Y) d = 0 := rfl

@[simp] theorem coeff_wire (f : Mor X Y) (d) :
    W.coeff (W.wire.map f) d = (W.eval d).map f := rfl

/-- The width evaluation functor on through matrices.
Prefer `W.coeff` when working on specified wires. -/
def win (d : ℝ) : AF W.int C where
  obj X := W.eval d X
  map {X Y} f := W.coeff (X := X) (Y := Y) f d
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl

/-- Rich wire systems.

* All ranks.
* All modules covered.
* Profile projection rule on any countable family of subobjects.
* Dually for quotients.

Here the maps can be through matrices: many applications construct them
as neutral or using fresh neutral wires. The projection/slice assertion is
the same in both directions: the image has the smaller profile pointwise. -/
class Rich : Prop where
  has_rank (r : ℝ) (hr : 0 ≤ r) : ∃ X, W.rank X = r
  cover (A : C) : ∃ d X, ∃ f : Mor (W.eval d X) A, f.Epic
  mds_sub (X Y : N) (d : ℕ → ℝ) (S : ∀ i, Sb (W.eval (d i) X)) :
    ∃ f : W.Mat X Y, ∀ i t,
      (len C).profile ((W.coeff f (d i)).push (S i)).obj t =
      min ((len C).profile (S i).obj t) (W.rank Y)
  mds_quot (X Y : N) (d : ℕ → ℝ) (S : ∀ i, Sb (W.eval (d i) Y)) :
    ∃ f : W.Mat X Y, ∀ i t,
      (len C).profile (W.coeff f (d i) ≫ₐ (S i).proj).range.obj t =
      min ((len C).profile (S i).quot t) (W.rank X)

export Rich (has_rank cover mds_sub mds_quot)

end Wires

end OAI.NumberTheory.Langlands
