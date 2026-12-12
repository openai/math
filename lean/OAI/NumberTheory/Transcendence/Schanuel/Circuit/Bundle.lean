module

public import Mathlib.Basic.Finite.Sum
public import Mathlib.Basic.Finite.Sigma
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fintype.BigOperators

/-!
# Bundles of wires

Circuits in the world of alphabets (`Type`). The finite tensor `packPi` of
states. To prove coherence we embed each type's states in a commutative monoid,
the state labels indexed by that alphabet (`Label`); labeling with a packed
state gives exactly the product of labels.

This is also a useful **proof technique**: to prove an equality of states
which is essentially rearranging tensor factors, open `BundleLabels`, use `label_injective`,
then simplify by `label_pack`, `label_run`, `label_packPi`. You are left with a
commutative monoid problem (`∏ i, _`); inspecting the atoms requires
checking equalities of functions.

See also the `circuit` tactic (which does much more for binary tensors,
and works in other worlds).

-/

@[expose] public section
namespace OAI.NumberTheory.Transcendence.Schanuel.Circuit

universe v

noncomputable section
variable {X : Type → Type v} [Wires X] {A B C : Type}

namespace BundleLabels

structure Ticket (X : Type → Type v) (Ω : Type) where
  reg : Type
  f : Ω → reg
  x : X reg

namespace Ticket

variable {Ω : Type}

instance : Setoid (Ticket X Ω) where
  r a b := ∃ e : a.reg ≃ b.reg, (∀ ω, e (a.f ω) = b.f ω) ∧ run e a.x = b.x
  iseqv := {
    refl _ := ⟨.refl _, fun _ => rfl, run_id _⟩
    symm := by
      rintro a b ⟨e, he, hx⟩
      exact ⟨e.symm, fun ω => e.symm_apply_eq.mpr (he ω).symm,
        hx ▸ run_inv e a.x⟩
    trans := by
      rintro a b c ⟨e, he, hx⟩ ⟨e', he', hx'⟩
      exact ⟨e.trans e', fun ω => (congrArg e' (he ω)).trans (he' ω),
        (run_seq e e' a.x).trans (hx ▸ hx')⟩
  }

def pair (a b : Ticket X Ω) : Ticket X Ω := ⟨_, fun ω => (a.f ω, b.f ω), a.x ⊠ b.x⟩

end Ticket

/-- Labels indexed by `Ω`: a state `x` on some alphabet, and a letter for each `ω`;
up to alphabet equivalence. -/
def Label (X : Type → Type v) [Wires X] (Ω : Type) := Quotient (α := Ticket X Ω) inferInstance

variable {Ω Ω' : Type}

def label (f : Ω → A) (x : X A) : Label X Ω := Quotient.mk _ ⟨A, f, x⟩

theorem label_injective : Function.Injective (label (X:=X) (@id A)) := by
  intro x y h
  change Quotient.mk' (Ticket.mk A id x) = Quotient.mk' (Ticket.mk A id y) at h
  obtain ⟨e, he, hx⟩ := Quotient.exact h
  have ee : e = .refl A := Equiv.ext he
  subst e
  exact (run_id _).symm.trans hx

instance : CommMonoid (Label X Ω) where
  one := label (fun _ => ()) (vac (X:=X))
  mul := Quotient.map₂ Ticket.pair <| by
    rintro a a' ⟨e, he, hx⟩ b b' ⟨e', he', hx'⟩
    exact ⟨Equiv.prodCongr e e', fun ω => Prod.ext (he ω) (he' ω),
      (run_par e e' a.x b.x).trans (congrArg₂ pack hx hx')⟩
  one_mul := Quotient.ind fun a => Quotient.sound ⟨Equiv.punitProd _, fun _ => rfl, run_left a.x⟩
  mul_one := Quotient.ind fun a => Quotient.sound ⟨Equiv.prodPUnit _, fun _ => rfl, run_right a.x⟩
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun a b c =>
    Quotient.sound ⟨Equiv.prodAssoc _ _ _, fun _ => rfl, run_assoc a.x b.x c.x⟩
  mul_comm a b := Quotient.inductionOn₂ a b fun a b =>
    Quotient.sound ⟨Equiv.prodComm a.reg b.reg, fun _ => rfl, run_swap a.x b.x⟩

@[simp]
theorem label_vac (f : Ω → unitR) : label f (vac (X:=X)) = 1 := rfl

@[simp]
theorem label_pack (f : Ω → A ◇ B) (x : X A) (y : X B) :
    label f (x ⊠ y) = label (fun ω => (f ω).1) x * label (fun ω => (f ω).2) y := rfl

@[simp]
theorem label_run (f : Ω → B) (e : A ⇝ B) (x : X A) :
    label f (run e x) = label (fun ω => (e : A ≃ B).symm (f ω)) x :=
  Eq.symm (Quotient.sound ⟨e, fun _ => Equiv.apply_symm_apply e _, rfl⟩)

end BundleLabels

open BundleLabels
variable {Ω : Type}
variable {I J : Type} {S : I → Type}

theorem exists_packPi [fi : Fintype I] (x : ∀ i, X (S i)) :
    ∃ y : X (∀ i, S i), ∀ (Ω) (f : Ω → ∀ i, S i),
      label f y = ∏ i, label (fun ω => f ω i) (x i) := by
  revert S
  revert I
  refine @Fintype.induction_empty_option _ ?of_equiv ?h_empty ?h_option
  case h_empty =>
    intro S x
    let e : Unit ≃ ∀ i, S i := Equiv.ofUnique _ _
    exact ⟨run e (vac (X:=X)), fun _ _ => by simp⟩
  case h_option =>
    intro I _ ih S x
    obtain ⟨y, hy⟩ := ih (fun i => x (some i))
    refine ⟨run Equiv.piOptionEquivProd.symm (x none ⊠ y), fun Ω f => ?_⟩
    rw [label_run, label_pack, hy, Fintype.prod_option]
    rfl
  case of_equiv =>
    intro I J _ e ih S x
    let := Fintype.ofEquiv _ e.symm
    obtain ⟨y, hy⟩ := ih (fun i => x (e i))
    refine ⟨run (Equiv.piCongrLeft S e) y, fun Ω f => ?_⟩
    rw [label_run, hy]
    exact e.prod_comp (fun j => label (fun ω => f ω j) (x j))

/-- The canonical finite tensor. -/
def packPi [Finite I] (x : ∀ i, X (S i)) : X (∀ i, S i) :=
  letI := Fintype.ofFinite I
  (exists_packPi x).choose

theorem label_packPi [fi : Fintype I] (f : Ω → ∀ i, S i) (x : ∀ i, X (S i)) :
    label f (packPi x) = ∏ i, label (fun ω => f ω i) (x i) := by
  unfold packPi
  conv_rhs => rw [← Subsingleton.elim (Fintype.ofFinite I) fi]
  let := Fintype.ofFinite I
  exact (exists_packPi x).choose_spec _ _

/-! ## Tensor rules -/

variable [Finite I] [Finite J]

theorem packPi_empty [IsEmpty I] (x : ∀ i, X (S i)) :
    packPi x = run (Equiv.ofUnique Unit (∀ i, S i)) (vac (X:=X)) := by
  let := Fintype.ofFinite I
  apply label_injective
  rw [label_run, label_packPi]
  simp

theorem packPi_reindex (x : ∀ i, X (S i)) (e : J ≃ I) :
    packPi x = run (Equiv.piCongrLeft S e) (packPi fun j => x (e j)) := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  apply label_injective
  rw [label_run, label_packPi, label_packPi, ← e.prod_comp]
  rfl

theorem packPi_option {S : Option I → Type} (x : ∀ i, X (S i)) :
    packPi x = run Equiv.piOptionEquivProd.symm
      (x none ⊠ packPi fun i => x (some i)) := by
  let := Fintype.ofFinite I
  apply label_injective
  rw [label_run, label_pack, label_packPi, label_packPi, Fintype.prod_option]
  rfl

theorem packPi_splitAt [DecidableEq I] (x : ∀ i, X (S i)) (i : I) :
    packPi x = run (Equiv.piSplitAt i S).symm
      (x i ⊠ packPi fun j : {j // j ≠ i} => x j) := by
  let := Fintype.ofFinite I
  apply label_injective
  rw [label_run, label_pack, label_packPi, label_packPi, Fintype.prod_eq_mul_prod_subtype_ne _ i]
  rfl

theorem packPi_split (x : ∀ i, X (S i)) (p : I → Prop) [DecidablePred p] :
    packPi x = run (Equiv.piEquivPiSubtypeProd p S).symm
      ((packPi fun i : Subtype p => x i) ⊠ packPi fun i : {i // ¬p i} => x i) := by
  let := Fintype.ofFinite I
  apply label_injective
  rw [label_run, label_pack, label_packPi, label_packPi, label_packPi,
    ← Fintype.prod_subtype_mul_prod_subtype p]
  rfl

theorem packPi_sum {S : I ⊕ J → Type} (x : ∀ i, X (S i)) :
    packPi x = run (Equiv.sumPiEquivProdPi S).symm
      ((packPi fun i => x (.inl i)) ⊠ packPi fun j => x (.inr j)) := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  apply label_injective
  rw [label_run, label_pack, label_packPi, label_packPi, label_packPi, Fintype.prod_sum_type]
  rfl

theorem packPi_sigma {J : I → Type} [∀ i, Finite (J i)] {S : Sigma J → Type}
    (x : ∀ i, X (S i)) :
    packPi x = run (Equiv.piCurry fun i j => S ⟨i,j⟩).symm
      (packPi fun i => packPi fun j => x ⟨i,j⟩) := by
  let := Fintype.ofFinite I
  let := fun i => Fintype.ofFinite (J i)
  apply label_injective
  rw [label_run, label_packPi, label_packPi, Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun _ _ => (label_packPi ..).symm

theorem packPi_run {T : I → Type} (e : ∀ i, S i ≃ T i) (x : ∀ i, X (S i)) :
    packPi (fun i => run (e i) (x i)) = run (Equiv.piCongrRight e) (packPi x) := by
  let := Fintype.ofFinite I
  apply label_injective
  rw [label_run, label_packPi, label_packPi]
  exact Finset.prod_congr rfl fun _ _ => label_run ..

theorem packPi_pack {T : I → Type} (x : ∀ i, X (S i)) (y : ∀ i, X (T i)) :
    packPi (fun i => x i ⊠ y i) =
      run (Equiv.arrowProdEquivProdArrow I S T).symm (packPi x ⊠ packPi y) := by
  let := Fintype.ofFinite I
  apply label_injective
  rw [label_run, label_pack, label_packPi, label_packPi, label_packPi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ => label_pack ..

/-! ## Tensor induction

Combine `nary_induction` with `packPi_splitAt`. No need to account for
reindexing; the only cases are empty, and splitting off one element.
-/

@[elab_as_elim]
theorem nary_induction
    {motive : (I : Type) → Fintype I → Prop}
    (empty : ∀ (I : Type) [f : Fintype I] [IsEmpty I], motive I f)
    (peel : ∀ (I : Type) [f : Fintype I] [DecidableEq I] (i : I),
      motive {j // j ≠ i} inferInstance → motive I f)
    (I : Type) (f : Fintype I) : motive I f := by
  classical
  cases isEmpty_or_nonempty I with
  | inl => exact empty I
  | inr h =>
    obtain ⟨i⟩ := h
    have : Fintype.card {j // j ≠ i} < Fintype.card I :=
      Fintype.card_subtype_lt (x:=i) (not_not_intro rfl)
    exact peel I i (@nary_induction motive empty peel _ _)
termination_by Fintype.card I

@[elab_as_elim]
theorem nary_induction_fin
    {motive : (I : Type) → Finite I → Prop}
    (empty : ∀ (I : Type) [f : Finite I] [IsEmpty I], motive I f)
    (peel : ∀ (I : Type) [f : Finite I] [DecidableEq I] (i : I),
      motive {j // j ≠ i} inferInstance → motive I f)
    (I : Type) (f : Finite I) : motive I f := by
  exact @nary_induction (fun j _ => motive j inferInstance)
    (fun i _ _ => empty i) (fun i _ _ => peel i) I (Fintype.ofFinite I)

/-- Example of `nary_induction_fin`. -/
theorem packPi_mem
    (P : ∀ {A}, X A → Prop)
    (hv : P vac)
    (hp : ∀ {A B} {x : X A} {y : X B}, P x → P y → P (x ⊠ y))
    (hr : ∀ {A B} (e : A ⇝ B) {x : X A}, P x → P (run e x))
    {I : Type} [f : Finite I] {S : I → Type} (x : ∀ i, X (S i)) (h : ∀ i, P (x i)) :
    P (packPi x) := by
  induction I, f using nary_induction_fin with
  | empty => rw [packPi_empty]; exact hr _ hv
  | peel I i ih =>
    rw [packPi_splitAt x i]
    exact hr _ (hp (h i) (ih _ fun j => h j))

end

end OAI.NumberTheory.Transcendence.Schanuel.Circuit
