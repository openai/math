/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
import Mathlib.Data.Fintype.Lattice
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import OAI.NumberTheory.RankCircuits.NSA.LegalRules

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

/-!
# Internal operations at the legality interface
-/

section
variable {I : Obj.{u}}

@[internal] def ISigma (A : I ⟶ᵢ fixed (Type v)) : Obj := ★(Sigma A)

namespace ISigma
variable {A : I ⟶ᵢ fixed (Type v)}

@[internal] def mk (i : I) (x : A i) : ISigma A := ★(⟨i,x⟩)
@[internal] def fst (z : ISigma A) : I := ★(z.1)
@[internal] def snd (z : ISigma A) : A (fst z) := ★(z.2)

@[simp] theorem fst_mk (i : I) (x : A i) : fst (mk i x) = i := by standardize; rfl
@[simp] theorem eta (z : ISigma A) : mk (fst z) (snd z) = z := by standardize; rfl

theorem mk_inj {i j : I} {x : A i} {y : A j} (h : mk i x = mk j y) :
    (⟨i,x⟩ : Σ k, Obj.El (A k)) = ⟨j,y⟩ := by
  have hij : i = j := by simpa using congrArg fst h
  subst j
  congr
  standardize with h
  exact eq_of_heq (Sigma.mk.inj h).2

theorem apply_mk {β : Sort w} (f : (i : I) → A i → β) (i : I) (x : A i) :
    f (fst (mk i x)) (snd (mk i x)) = f i x :=
  congrArg (fun p : Σ k, Obj.El (A k) => f p.1 p.2) (mk_inj (eta _))

end ISigma
end


section
variable {A : Obj.{u}} {B : Obj.{v}}

theorem arr_nonempty (f : A → B) : Nonempty (A ⟶ᵢ B) := by
  by_cases h : Nonempty A
  · exact ⟨iconst _ (f h.some)⟩
  · standardize with h
    exact ⟨fun x => (h ⟨x⟩).elim⟩

/-- Pack a function on internal types as an internal map.
Junk if the function isn't internal. -/
def ipack (f : A → B) : A ⟶ᵢ B := by
  classical
  exact if h : IsInternal f then h.choose else (arr_nonempty f).some

theorem ipack_apply_of_internal {f : A → B} (h : IsInternal f) (a : A) :
    ipack f a = f a := by
  unfold ipack
  rw [dite_eq_left h]
  exact (congrFun h.choose_spec a).symm

theorem ipack_apply [Testable A] {f : A → B} (h : Legal f) (a : A) :
    ipack f a = f a :=
  ipack_apply_of_internal h.internal _

end


section
variable {I : Probe} {A : I ⟶ᵢ fixed (Type u)}

@[internal] def unboxMap (g : ISigma A ⟶ᵢ Dyn.{v}) (i : I) (B : Obj.{v})
    (h : ∀ x : A i, ∃ y : B, g (ISigma.mk i x) = ibox y) :
    A i ⟶ᵢ B :=
  ★(fun x => (h x).choose)

theorem unboxMap_spec (g : ISigma A ⟶ᵢ Dyn.{v}) (i : I) (B : Obj.{v})
    (h : ∀ x : A i, ∃ y : B, g (ISigma.mk i x) = ibox y) (x : A i) :
    g (ISigma.mk i x) = ibox (unboxMap g i B h x) := by
  standardize
  exact (h x).choose_spec

end

instance testable_prod (A : Obj) (B : Obj) [ha : Testable A] [hb : Testable B] :
    Testable (A ×ᵢ B) := by
  obtain ⟨_,m,h⟩ := ha
  obtain ⟨_,n,k⟩ := hb
  exact ⟨inferInstance,m+n,by
    standardize with h k
    rw [Nat.card_prod,pow_add]
    exact Nat.mul_le_mul h k⟩

instance testable_sub (A : Obj) (p : IPred A) [ha : Testable A] : Testable (ISub p) := by
  obtain ⟨fin,m,h⟩ := ha
  exact ⟨inferInstance,m,by
    standardize with fin h
    exact (Nat.card_le_card_of_injective _ Subtype.val_injective).trans h⟩

instance testable_sigma (I : Obj) (A : I ⟶ᵢ fixed (Type v))
    [ha : Testable I] [hb : ∀ i, Testable (A i)] : Testable (ISigma A) := by
  obtain ⟨fin,m,h⟩ := ha
  have f : ∀ i, HFinite (A i) := fun i => (hb i).finite
  constructor
  · standardize with fin f
    let := Fintype.ofFinite I
    let (i : I) := Fintype.ofFinite (A i)
    infer_instance
  by_cases e : Nonempty I
  swap
  · exact ⟨0,by
      standardize with e
      have : IsEmpty (Sigma A) := ⟨fun x => e ⟨x.1⟩⟩
      simp⟩
  obtain ⟨i,g⟩ : ∃ i : I, ★(Nat.card (Sigma A) ≤ Nat.card I * Nat.card (A i)) := by
    standardize with fin f e
    let := Fintype.ofFinite I
    obtain ⟨i,hi⟩ := Finite.exists_max (fun i => Nat.card (A i))
    refine ⟨i, ?_⟩

    rw [Nat.card_sigma]
    calc
      _ ≤ ∑ _j : I, Nat.card (A i) := Finset.sum_le_sum (fun j _ => hi j)
      _ = _ := by simp [Nat.card_eq_fintype_card]
  obtain ⟨n,k⟩ := (hb i).card
  refine ⟨m+n,?_⟩
  standardize with h k g
  rw [pow_add]
  exact g.trans (Nat.mul_le_mul h k)

@[legal] theorem plot_ipack {I : Probe} {A : I → Obj} {B : I → Obj} [∀ i, Testable (A i)]
    {f : ∀ i, A i → B i} (hA : Plot A) (hB : Plot B) (hf : Plot f) :
    Plot (fun i => ipack (f i)) := by
  obtain ⟨A,rfl⟩ := hA.internal
  let z (i) (x) := ibox (f i x)
  have hz : Legal (fun p : ISigma A => z (ISigma.fst p) (ISigma.snd p)) := by
    unfold z
    legal
  obtain ⟨g,hg⟩ := hz.internal
  have spec (i : I) (x : A i) : g (ISigma.mk i x) = ibox (f i x) :=
    (congrFun hg _).symm.trans (ISigma.apply_mk z i x)


  have hw (i : I) (x : A i) : ∃ y : B i, g (ISigma.mk i x) = ibox y := ⟨_,spec i x⟩
  have e : (fun i => ipack (f i)) = fun i => unboxMap g i (B i) (hw i) := by
    funext i
    have eq : f i = unboxMap g i (B i) (hw i) :=
      funext fun x => ibox_inj ((spec i x).symm.trans (unboxMap_spec ..))
    exact arr_ext fun x => (ipack_apply_of_internal ⟨_,eq⟩ x).trans (congrFun eq x)
  rw [e]
  legal


/-- Pack a predicate on an internal type. Junk if not an internal predicate. -/
def ppred {A : Obj} (p : A → Prop) : IPred A :=
  ipack (fun x => std (p x))

theorem mem_ppred {A : Obj} [Testable A] {p : A → Prop}
    (hp : Legal p) (a : A) : a ∈ ppred p ↔ p a := by
  unfold ppred
  change Truth _ ↔ _
  rw [ipack_apply (by legal),truth_std]

@[legal] theorem plot_ppred {I : Probe} {A : I → Obj} [∀ i, Testable (A i)]
    {p : ∀ i, A i → Prop} (hA : Plot A) (hp : Plot p) :
    Plot (fun i => ppred (p i)) := by unfold ppred; legal

section


@[internal] def iAll {A : Obj} (p : IPred A) : Prop := ★(∀ x, p x)

theorem iAll_iff {A : Obj} (p : IPred A) : iAll p ↔ ∀ x, x ∈ p := by
  standardize
  rfl

variable {I : Probe} {A : I → Obj} [∀ i, Testable (A i)] {p : ∀ i, A i → Prop}

@[legal] theorem plot_internal_forall (hA : Plot A) (hp : Plot p) :
    Plot (fun i => ∀ x, p i x) := by
  have e : (fun i => ∀ x, p i x) = fun i => iAll (ppred (p i)) :=
    funext fun i => propext ((iAll_iff _).trans
      (forall_congr' fun _ => mem_ppred (hp.legal i) _)).symm
  rw [e]
  legal


@[legal] theorem plot_internal_exists (hA : Plot A) (hp : Plot p) :
    Plot (fun i => ∃ x, p i x) := by
  have e : (fun i => ∃ x, p i x) = (fun i => ¬ ∀ x, ¬p i x) := by simp
  rw [e]
  legal

end
@[legal] theorem legal_truthData : Legal truthData := by
  unfold truthData
  legal

end OAI.NumberTheory.RankCircuits.NSA
