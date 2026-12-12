module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic.Abel

/-!
# Highest weight module

We give a direct recursive construction, avoiding any PBW prerequisites.

The input (`Highest.Setup`) is a Lie algebra split into positive (P)
and nonpositive (B) subalgebras, with a linear functional vanishing on
P and [B,B]. The output is a cyclic module of coefficient states —
scalar functions of words on the positive basis. Each positive basis
element acts by shifting, and each B-element acts on the empty-word
coefficient according to the functional. The generator is the vacuum
(empty-word basis vector).

See `Highest.exists_module`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.Root.Highest

open Module

attribute [local instance 100] LieRing.ofAssociativeRing

variable (k L I : Type) [Field k] [LieRing L] [LieAlgebra k L]

structure Setup where
  P : Submodule k L
  B : Submodule k L
  split : IsCompl P B
  pos {x y} : x ∈ P → y ∈ P → ⁅x, y⁆ ∈ P
  nonpos {x y} : x ∈ B → y ∈ B → ⁅x, y⁆ ∈ B
  basis : Basis I k P
  wt : L →ₗ[k] k
  killed {x} : x ∈ P → wt x = 0
  character {x y} : x ∈ B → y ∈ B → wt ⁅x, y⁆ = 0

abbrev State := List I → k

variable {k L I}

def vacuum : State k I
| [] => 1
| _::_ => 0

def shift (i : I) : End k (State k I) :=
  LinearMap.pi fun w => LinearMap.proj (i :: w)

namespace Setup

variable (H : Setup k L I)

def S : L →ₗ[k] End k (State k I) :=
  H.basis.constr k shift ∘ₗ H.P.projectionOnto H.B H.split

abbrev letter (i : I) : L := (H.basis i).val

variable {x y e f : L} {s : State k I}

lemma S_letter (i : I) : H.S (H.letter i) = shift i := by
  rw [S,letter,LinearMap.comp_apply,Submodule.projectionOnto_apply_left,Basis.constr_basis]

lemma S_letter_apply (i : I) (s : State k I) (w : List I) :
    H.S (H.letter i) s w = s (i :: w) := by
  rw [S_letter]; rfl

lemma S_zero (hx : x ∈ H.B) : H.S x = 0 := by
  rw [S,LinearMap.comp_apply,
    show H.P.projectionOnto H.B H.split x = 0 from
      Submodule.projectionOnto_apply_right H.split ⟨x,hx⟩,
    map_zero]

lemma S_vacuum (he : e ∈ H.P) : H.S e vacuum = 0 := by
  have heq : (H.S.flip vacuum).comp H.P.subtype = 0 := by
    refine H.basis.ext fun i => ?_
    change H.S (H.letter i) vacuum = 0
    rw [S_letter]
    rfl
  simpa only [LinearMap.comp_apply,LinearMap.flip_apply,Submodule.coe_subtype,
    LinearMap.zero_apply] using DFunLike.congr_fun heq ⟨e,he⟩

/-- Recursive definition of action, coefficient by coefficient. -/
def coeff : List I → (L →ₗ[k] State k I →ₗ[k] k)
| [] =>
    let ε : State k I →ₗ[k] k := LinearMap.proj []
    H.wt.smulRight ε + LinearMap.llcomp k _ _ _ ε ∘ₗ H.S
| i :: w => LinearMap.lcomp k _ (H.S (H.letter i)) ∘ₗ coeff w +
    coeff w ∘ₗ LieAlgebra.ad k L (H.letter i)

def A : L →ₗ[k] End k (State k I) where
  toFun x := LinearMap.pi fun w => H.coeff w x
  map_add' x y := LinearMap.ext fun s => funext fun w =>
    DFunLike.congr_fun (map_add (H.coeff w) x y) s
  map_smul' a x := LinearMap.ext fun s => funext fun w =>
    DFunLike.congr_fun (map_smul (H.coeff w) a x) s

lemma A_nil (x) (s) :
    H.A x s [] = H.wt x * s [] + H.S x s [] := by
  change H.coeff [] x s = _
  rw [coeff]; rfl

lemma A_weight (hx : x ∈ H.B) (s) :
    H.A x s [] = H.wt x * s [] := by
  rw [A_nil,H.S_zero hx]; exact add_zero _

lemma A_cons (x) (s) (i w) :
    H.A x s (i :: w) =
      H.A x (H.S (H.letter i) s) w + H.A ⁅H.letter i,x⁆ s w := by
  change H.coeff (i :: w) x s = _
  rw [coeff]; rfl

lemma S_A (he : e ∈ H.P) (x : L) :
    ⁅H.S e,H.A x⁆ = H.A ⁅e,x⁆ := by
  let lhs := (LieAlgebra.ad k _).toLinearMap.flip (H.A x) ∘ₗ H.S
  let rhs := H.A ∘ₗ (LieAlgebra.ad k L).toLinearMap.flip x
  have heq : lhs.comp H.P.subtype = rhs.comp H.P.subtype := by
    refine H.basis.ext fun i => LinearMap.ext fun s => funext fun w => ?_
    change H.S (H.letter i) (H.A x s) w - H.A x (H.S (H.letter i) s) w =
      H.A ⁅H.letter i,x⁆ s w
    rw [S_letter_apply,A_cons,add_sub_cancel_left]
  simpa only [lhs,rhs,LinearMap.comp_apply,LinearMap.flip_apply,LieHom.coe_toLinearMap,
    LieAlgebra.ad_apply,Submodule.coe_subtype] using DFunLike.congr_fun heq ⟨e,he⟩

lemma S_A_apply (he : e ∈ H.P) (x : L) (s : State k I) :
    H.S e (H.A x s) = H.A ⁅e,x⁆ s + H.A x (H.S e s) :=
  sub_eq_iff_eq_add.mp (DFunLike.congr_fun (H.S_A he x) s)

/-! Restrict to cyclic states. -/

inductive Valid (H : Setup k L I) : State k I → Prop
| vacuum : Valid H vacuum
| zero : Valid H 0
| add {u v} : Valid H u → Valid H v → Valid H (u+v)
| smul (a : k) {u} : Valid H u → Valid H (a • u)
| act (x : L) {u} : Valid H u → Valid H (H.A x u)

lemma S_valid (he : e ∈ H.P) (hs : H.Valid s) : H.Valid (H.S e s) := by
  induction hs with
  | vacuum => rw [H.S_vacuum he]; exact .zero
  | zero => rw [map_zero]; exact .zero
  | add _ _ iu iv => rw [map_add]; exact .add iu iv
  | smul _ _ iu => rw [map_smul]; exact .smul _ iu
  | act x hu iu => rw [H.S_A_apply he]; exact .add (.act _ hu) (.act _ iu)

lemma kills (D : End k (State k I)) (hv : D vacuum = 0)
    (hc : ∀ x, ⁅D,H.A x⁆ = 0) (hs : H.Valid s) : D s = 0 := by
  induction hs with
  | vacuum => exact hv
  | zero => rw [map_zero]
  | add _ _ iu iv => rw [map_add,iu,iv,add_zero]
  | smul _ _ iu => rw [map_smul,iu,smul_zero]
  | @act x u _ iu =>
    have he : D (H.A x u) = H.A x (D u) :=
      sub_eq_zero.mp (DFunLike.congr_fun (hc x) u)
    rw [he,iu,map_zero]

lemma S_S (he : e ∈ H.P) (hf : f ∈ H.P) (hs : H.Valid s) :
    H.S e (H.S f s) = H.S ⁅e,f⁆ s + H.S f (H.S e s) := by
  suffices (⁅H.S e,H.S f⁆ - H.S ⁅e,f⁆) s = 0 from
    sub_eq_iff_eq_add.mp (sub_eq_zero.mp this)
  apply H.kills _ _ _ hs
  · change H.S e (H.S f vacuum) - H.S f (H.S e vacuum) - H.S ⁅e,f⁆ vacuum = 0
    rw [H.S_vacuum he,H.S_vacuum hf,H.S_vacuum (H.pos he hf),map_zero,map_zero,
      sub_zero,sub_zero]
  · intro x
    rw [sub_lie, lie_lie, H.S_A hf, H.S_A he, H.S_A he, H.S_A hf, H.S_A (H.pos he hf),
      ← map_sub, ← lie_lie, sub_self]

lemma A_eq (he : e ∈ H.P) (hs : H.Valid s) : H.A e s = H.S e s := by
  funext w
  induction w generalizing e s with
  | nil => rw [A_nil,H.killed he,zero_mul,zero_add]
  | cons i w ih =>
    have hi : H.letter i ∈ H.P := (H.basis i).prop
    rw [← H.S_letter_apply i (H.A e s), ← H.S_letter_apply i (H.S e s),
      H.S_A_apply hi, H.S_S hi he hs,
      Pi.add_apply,Pi.add_apply, ih (H.pos hi he) hs, ih he (H.S_valid hi hs)]

/-! Defect of the action. -/

def D (x y : L) : End k (State k I) :=
  ⁅H.A x,H.A y⁆ - H.A ⁅x,y⁆

lemma D_apply (x y : L) (s) :
    H.D x y s = H.A x (H.A y s) - H.A y (H.A x s) - H.A ⁅x,y⁆ s := rfl

lemma S_D (he : e ∈ H.P) (x y : L) :
    ⁅H.S e,H.D x y⁆ = H.D ⁅e,x⁆ y + H.D x ⁅e,y⁆ := by
  rw [D,D,D,lie_sub,leibniz_lie,H.S_A he,H.S_A he,H.S_A he,leibniz_lie e x y,map_add]
  abel

lemma D_add (x x' y : L) : H.D (x + x') y = H.D x y + H.D x' y := by
  rw [D,D,D,map_add,add_lie,add_lie,map_add]
  abel

lemma D_skew (x y : L) : H.D x y = - H.D y x := by
  rw [D,D,← lie_skew (H.A x),← lie_skew x,map_neg]
  abel

lemma D_pos (he : e ∈ H.P) (y) (hs : H.Valid s) : H.D e y s = 0 := by
  rw [D_apply,H.A_eq he (.act _ hs),H.A_eq he hs,H.S_A_apply he,
    add_sub_cancel_right,sub_self]

lemma D_nil (x y) (hs : H.Valid s) : H.D x y s [] = 0 := by
  obtain ⟨e,he,b,hb,rfl⟩ := Submodule.mem_sup.mp
    (H.split.sup_eq_top.ge (show x ∈ (⊤ : Submodule k L) from trivial))
  rw [D_add,LinearMap.add_apply,H.D_pos he _ hs,zero_add,H.D_skew b]
  obtain ⟨f,hf,c,hc,rfl⟩ := Submodule.mem_sup.mp
    (H.split.sup_eq_top.ge (show y ∈ (⊤ : Submodule k L) from trivial))
  rw [D_add,LinearMap.neg_apply,LinearMap.add_apply,H.D_pos hf _ hs,zero_add,
    D_apply,Pi.neg_apply,Pi.sub_apply,Pi.sub_apply,H.A_weight hc,H.A_weight hb,
    H.A_weight hb,H.A_weight hc,H.A_weight (H.nonpos hc hb),H.character hc hb,
    zero_mul,mul_left_comm,sub_self,sub_self,neg_zero]

lemma D_zero (x y) (hs : H.Valid s) : H.D x y s = 0 := by
  funext w
  change H.D x y s w = 0
  induction w generalizing x y s with
  | nil => exact H.D_nil x y hs
  | cons i w ih =>
    have hi : H.letter i ∈ H.P := (H.basis i).prop
    have eq : H.S (H.letter i) (H.D x y s) =
        (H.D ⁅H.letter i,x⁆ y s + H.D x ⁅H.letter i,y⁆ s) +
        H.D x y (H.S (H.letter i) s) :=
      sub_eq_iff_eq_add.mp (DFunLike.congr_fun (H.S_D hi x y) s)
    rw [← H.S_letter_apply i (H.D x y s),eq,Pi.add_apply,Pi.add_apply,
      ih _ _ hs, ih _ _ hs, ih _ _ (H.S_valid hi hs),add_zero,add_zero]

def space : Submodule k (State k I) where
  carrier := {s | H.Valid s}
  zero_mem' := .zero
  add_mem' := .add
  smul_mem' a _ := .smul a

abbrev ringModule : LieRingModule L H.space where
  bracket x s := ⟨H.A x s, .act x s.prop⟩
  add_lie x y s := Subtype.ext (DFunLike.congr_fun (map_add H.A x y) s.val)
  lie_add x s t := Subtype.ext (map_add (H.A x) s.val t.val)
  leibniz_lie x y s := Subtype.ext (sub_eq_iff_eq_add.mp
    (sub_eq_zero.mp (H.D_zero x y s.prop)))

end Setup

/-- Cyclicity in terms of stable subspaces. -/
def Cyclic (k L : Type) [Field k] [LieRing L] {V : Type} [AddCommGroup V] [Module k V]
    [LieRingModule L V] (v : V) : Prop :=
  ∀ W : Submodule k V, v ∈ W → (∀ x : L, ∀ u ∈ W, ⁅x,u⁆ ∈ W) → ∀ u, u ∈ W

theorem exists_module (H : Setup k L I) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module k V)
        (_ : LieRingModule L V) (_ : LieModule k L V) (v : V) (c : List I → V →ₗ[k] k),
      Cyclic k L v ∧ c [] v = 1 ∧
      (∀ x ∈ H.P, ⁅x,v⁆ = 0) ∧
      (∀ x ∈ H.B, ∀ u : V, c [] ⁅x,u⁆ = H.wt x * c [] u) ∧
      (∀ i u w, c (i :: w) u = c w ⁅H.letter i,u⁆) ∧
      ∀ u, (∀ w, c w u = 0) → u = 0 := by
  let := H.ringModule
  have hm : LieModule k L H.space := {
    smul_lie := fun a x s => Subtype.ext (DFunLike.congr_fun (map_smul H.A a x) s.val)
    lie_smul := fun a x s => Subtype.ext (map_smul (H.A x) a s.val)
  }
  refine ⟨_, _, _, _, hm, ⟨vacuum,.vacuum⟩, (fun w => LinearMap.proj w ∘ₗ H.space.subtype),
    ?_, rfl, ?_, ?_, ?_, ?_⟩
  · rintro W hv ha ⟨u,hu⟩
    change H.Valid u at hu
    induction hu with
    | vacuum => exact hv
    | zero => exact W.zero_mem
    | add _ _ iu iv => exact W.add_mem iu iv
    | smul _ _ iu => exact W.smul_mem _ iu
    | act x _ iu => exact ha x _ iu
  · exact fun x hx => Subtype.ext ((H.A_eq hx .vacuum).trans (H.S_vacuum hx))
  · exact fun _ hx u => H.A_weight hx u.val
  · intro i u w
    change u.val (i :: w) = H.A (H.letter i) u.val w
    have hi : H.letter i ∈ H.P := (H.basis i).prop
    rw [H.A_eq hi u.prop, H.S_letter_apply]
  · exact fun _ h => Subtype.ext (funext h)

end OAI.NumberTheory.Transcendence.Groups.Root.Highest
