module

public import OAI.Yamabe.Cohomology.Cochains
public import OAI.Yamabe.Cohomology.CochainComplex
public import OAI.Yamabe.Cohomology.CupAlgebra
public import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace OAI

/-!
# Alexander–Spanier cochains, as a quotient

`A X`: the (untyped) rational Alexander–Spanier cochain complex. Cochains begin as
arbitrary functions on nonempty finite lists in X (see `TupleCochain`). We identify cochains
agreeing locally, i.e. on all lists inside sufficiently small neighborhoods; the
agreement here can be taken **uniform across list lengths**. Each fixed degree is
the ordinary Alexander–Spanier definition, and working simultaneously with all
degrees avoids transports.

We do *not* use the assertion that every cochain is the sum of its homogeneous
components.
-/

noncomputable section

namespace Yamabe.Cohomology.AlexanderSpanier

open Set Filter Topology

variable {X Y Z : Type*}

public section
namespace TupleCochain

/-- Equality on lists in a subset. -/
@[expose] def Agrees (s : Set X) (a b : TupleCochain X) : Prop :=
  pull ((↑) : s → X) a = pull ((↑) : s → X) b

variable {s t : Set X} {a a' b b' c : TupleCochain X}

lemma Agrees.rfl : Agrees s a a := Eq.refl _
lemma Agrees.symm (h : Agrees s a b) : Agrees s b a := Eq.symm h
lemma Agrees.trans (h : Agrees s a b) (k : Agrees s b c) : Agrees s a c := Eq.trans h k

lemma agrees_iff :
    Agrees s a b ↔ ∀ x ∈ s, ∀ l : List X, (∀ y ∈ l, y ∈ s) → a.run x l = b.run x l := by
  constructor
  · intro h x hx l hl
    have exists_list : ∃ k : List s, k.map (↑) = l := by
      induction l with
      | nil => exact ⟨[],rfl⟩
      | cons y l ih =>
        obtain ⟨k,rfl⟩ := ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))
        exact ⟨⟨y,hl y (List.mem_cons_self ..)⟩::k,rfl⟩
    obtain ⟨k,rfl⟩ := exists_list
    simpa only [pull_run] using congrArg (fun z : TupleCochain s => z.run ⟨x,hx⟩ k) h
  · intro h
    unfold Agrees
    ext x l
    simp only [pull_run]
    exact h x x.property _ (by simp; exact fun _ hy _ => hy)

lemma Agrees.mono (h : Agrees s a b) (ht : t ⊆ s) : Agrees t a b :=
  agrees_iff.mpr fun x hx l hl => agrees_iff.mp h x (ht hx) l (fun y hy => ht (hl y hy))

lemma Agrees.pull (h : Agrees s a b) {f : Y → X} {v : Set Y} (hf : MapsTo f v s) :
    Agrees v (TupleCochain.pull f a) (TupleCochain.pull f b) := by
  rw [agrees_iff]
  intro x hx l hl
  rw [pull_run, pull_run]
  apply agrees_iff.mp h _ (hf hx)
  intro y hy
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
  exact hf (hl z hz)

lemma Agrees.add (h : Agrees s a a') (k : Agrees s b b') :
    Agrees s (a+b) (a'+b') := by
  rw [Agrees, map_add, map_add, h, k]

lemma Agrees.mul (h : Agrees s a a') (k : Agrees s b b') :
    Agrees s (a*b) (a'*b') := by
  rw [Agrees, map_mul, map_mul, h, k]

lemma Agrees.sub (h : Agrees s a a') (k : Agrees s b b') :
    Agrees s (a-b) (a'-b') := by
  rw [Agrees, map_sub, map_sub, h, k]

lemma Agrees.neg (h : Agrees s a a') :
    Agrees s (-a) (-a') := by
  rw [Agrees, map_neg, map_neg, h]

lemma Agrees.smul (h : Agrees s a a') (r : ℚ) :
    Agrees s (r • a) (r • a') := by
  rw [Agrees, map_smul, map_smul, h]

lemma Agrees.d (h : Agrees s a a') :
    Agrees s (TupleCochain.d a) (TupleCochain.d a') := by
  rw [Agrees, pull_d, pull_d, h]

lemma Agrees.σ (h : Agrees s a a') :
    Agrees s (TupleCochain.σ a) (TupleCochain.σ a') := by
  rw [Agrees, pull_σ, pull_σ, h]

lemma Agrees.p (h : Agrees s a a') (n : ℤ) :
    Agrees s (TupleCochain.p n a) (TupleCochain.p n a') := by
  rw [Agrees, pull_p, pull_p, h]

variable [TopologicalSpace X] {x : X}

@[expose] def GermEq (x : X) (a b : TupleCochain X) : Prop :=
  ∃ s ∈ 𝓝 x, Agrees s a b

lemma GermEq.add (h : GermEq x a a') (k : GermEq x b b') :
    GermEq x (a+b) (a'+b') := by
  obtain ⟨u,hu,h⟩ := h
  obtain ⟨v,hv,k⟩ := k
  exact ⟨_, inter_mem hu hv, (h.mono inter_subset_left).add (k.mono inter_subset_right)⟩

lemma GermEq.mul (h : GermEq x a a') (k : GermEq x b b') :
    GermEq x (a*b) (a'*b') := by
  obtain ⟨u,hu,h⟩ := h
  obtain ⟨v,hv,k⟩ := k
  exact ⟨_, inter_mem hu hv, (h.mono inter_subset_left).mul (k.mono inter_subset_right)⟩

lemma GermEq.sub (h : GermEq x a a') (k : GermEq x b b') :
    GermEq x (a-b) (a'-b') := by
  obtain ⟨u,hu,h⟩ := h
  obtain ⟨v,hv,k⟩ := k
  exact ⟨_, inter_mem hu hv, (h.mono inter_subset_left).sub (k.mono inter_subset_right)⟩

lemma GermEq.neg (h : GermEq x a a') :
    GermEq x (-a) (-a') := by
  obtain ⟨u,hu,h⟩ := h
  exact ⟨_,hu,h.neg⟩

lemma GermEq.smul (h : GermEq x a a') (r : ℚ) :
    GermEq x (r • a) (r • a') := by
  obtain ⟨u,hu,h⟩ := h
  exact ⟨_,hu,h.smul r⟩

lemma GermEq.d (h : GermEq x a a') :
    GermEq x (TupleCochain.d a) (TupleCochain.d a') := by
  obtain ⟨u,hu,h⟩ := h
  exact ⟨_,hu,h.d⟩

lemma GermEq.σ (h : GermEq x a a') :
    GermEq x (TupleCochain.σ a) (TupleCochain.σ a') := by
  obtain ⟨u,hu,h⟩ := h
  exact ⟨_,hu,h.σ⟩

lemma GermEq.p (h : GermEq x a a') (n : ℤ) :
    GermEq x (TupleCochain.p n a) (TupleCochain.p n a') := by
  obtain ⟨u,hu,h⟩ := h
  exact ⟨_,hu,h.p n⟩

lemma GermEq.rfl : GermEq x a a := ⟨_, Filter.univ_mem, .rfl⟩

lemma GermEq.symm (h : GermEq x a b) : GermEq x b a :=
  let ⟨_,hu,k⟩ := h; ⟨_,hu,k.symm⟩

lemma GermEq.trans (h : GermEq x a b) (k : GermEq x b c) : GermEq x a c := by
  obtain ⟨u,hu,h⟩ := h
  obtain ⟨v,hv,k⟩ := k
  exact ⟨_, inter_mem hu hv, (h.mono inter_subset_left).trans (k.mono inter_subset_right)⟩

lemma GermEq.eventually (h : GermEq x a b) : ∀ᶠ y in 𝓝 x, GermEq y a b := by
  obtain ⟨u,hu,h⟩ := h
  exact (eventually_eventually_nhds.mpr hu).mono fun _ k => ⟨_,k,h⟩

lemma GermEq.pull [TopologicalSpace Y] {y : Y}
    (h : GermEq x a b) {f : Y → X} (hf : Tendsto f (𝓝 y) (𝓝 x)) :
    GermEq y (TupleCochain.pull f a) (TupleCochain.pull f b) := by
  obtain ⟨u,hu,h⟩ := h
  exact ⟨_,hf hu,h.pull (mapsTo_preimage ..)⟩

end TupleCochain
end

open TupleCochain (GermEq)
variable [TopologicalSpace X]

private def rel (X : Type*) [TopologicalSpace X] : Ideal (TupleCochain X) where
  carrier := {a | ∀ x, GermEq x a 0}
  zero_mem' _ := .rfl
  add_mem' h k x := by simpa using (h x).add (k x)
  smul_mem' a b h x := by simpa using (GermEq.rfl (a := a)).mul (h x)

private instance : (rel X).IsTwoSided where
  mul_mem_of_left a h x := by simpa using (h x).mul (GermEq.rfl (a := a))

private abbrev Cochains (X : Type*) [TopologicalSpace X] := TupleCochain X ⧸ rel X

private def mk : TupleCochain X →ₐ[ℚ] Cochains X := Ideal.Quotient.mkₐ _ _

private lemma mk_surj : Function.Surjective (mk (X := X)) := Ideal.Quotient.mk_surjective

private lemma mk_eq {a b : TupleCochain X} :
    mk a = mk b ↔ ∀ x, GermEq x a b := by
  rw [show mk a = mk b ↔ a-b ∈ rel X from Ideal.Quotient.eq]
  change (∀ x, GermEq x (a-b) 0) ↔ _
  constructor
  · intro h x
    simpa using (h x).add (GermEq.rfl (a := b))
  · intro h x
    simpa using (h x).sub (GermEq.rfl (a := b))

private theorem split_exists : ∃ g : Cochains X →ₗ[ℚ] TupleCochain X, ∀ q, mk (g q) = q := by
  obtain ⟨g,h⟩ := (mk (X := X)).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr mk_surj)
  exact ⟨g,fun q => LinearMap.congr_fun h q⟩

private def split : Cochains X →ₗ[ℚ] TupleCochain X := split_exists.choose

private theorem split_eq (q : Cochains X) : mk (split q) = q := split_exists.choose_spec q

private def op (f : TupleCochain X →ₗ[ℚ] TupleCochain X) : Cochains X →ₗ[ℚ] Cochains X :=
  mk.toLinearMap ∘ₗ f ∘ₗ split

private theorem op_d_mk (a : TupleCochain X) : op TupleCochain.d (mk a) = mk (TupleCochain.d a) :=
  mk_eq.mpr fun x => (mk_eq.mp (split_eq (mk a)) x).d

private theorem op_p_mk (n : ℤ) (a : TupleCochain X) : op (TupleCochain.p n) (mk a) = mk
    (TupleCochain.p n a) :=
  mk_eq.mpr fun x => (mk_eq.mp (split_eq (mk a)) x).p n

public def cochainComplex (X : Type*) [TopologicalSpace X] : RationalComplex where
  carrier := Cochains X
  d := op TupleCochain.d
  p n := op (TupleCochain.p n)
  d_comp_d := by
    intro x
    obtain ⟨a,rfl⟩ := mk_surj x
    rw [op_d_mk, op_d_mk, TupleCochain.d_d, map_zero]
  project_comp := by
    intro m n x
    obtain ⟨a,rfl⟩ := mk_surj x
    rw [op_p_mk, op_p_mk, op_p_mk, TupleCochain.p_p]
    split <;> simp_all
  d_project := by
    intro n x
    obtain ⟨a,rfl⟩ := mk_surj x
    rw [op_p_mk, op_d_mk, op_d_mk, op_p_mk, TupleCochain.d_p]

public def cochainComplex.product : ProductData (cochainComplex X) :=
    ProductData.ofAlgebra (Cochains X)

public instance : Ring (cochainComplex X) := cochainComplex.product.toRing

public instance : Algebra ℚ (cochainComplex X) := cochainComplex.product.toMonopole

public section
namespace cochainComplex

def of : TupleCochain X →ₐ[ℚ] (cochainComplex X) :=
  AlgHom.ofLinearMap mk.toLinearMap (map_one mk) (map_mul mk)

theorem of_surjective : Function.Surjective (of (X := X)) := mk_surj

theorem of_eq {a b : TupleCochain X} : of a = of b ↔ ∀ x, GermEq x a b := mk_eq

theorem d_of (a : TupleCochain X) : (cochainComplex X).d (of a) = of (TupleCochain.d a) := op_d_mk a

theorem p_of (n : ℤ) (a : TupleCochain X) : (cochainComplex X).p n (of a) = of
    (TupleCochain.p n a) := op_p_mk n a

/-- Arbitrary linear splitting; useful in local extensions. -/
def representative : (cochainComplex X) →ₗ[ℚ] TupleCochain X := split

@[simp] theorem of_rep (a : cochainComplex X) : of (representative a) = a := split_eq a

end cochainComplex

end

end Yamabe.Cohomology.AlexanderSpanier

end

end OAI
