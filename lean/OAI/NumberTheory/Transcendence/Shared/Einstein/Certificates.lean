module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Certificates for the `einstein` tactic

We elaborate a contraction (iterated sums, multiplications, etc.) to a
variable-assignment combinatorics. A world is a valid assignment — satisfying
all filters, deltas, etc. `Rep` asserts that the contraction equals the total
weight of this finite world type. It composes easily; the types are finite by
construction, not requiring inference of any new finite instances in the tactic.

To compare two contractions, it suffices to build a weight-preserving bijection.
`certify` uses the following certificate format. We parameterize the graph of
the bijection, via its universal quantifier `G`. Provide maps assigning the
other world, with correctness w.r.t. `G`, and computation rules on the graph
to ensure they are inverses. Provide also weight equality on the graph.

This is designed for `G p = (∀ parameters, conditions → p (worldL ...) (worldR ...))`
where the maps are defined via dependent pattern matching with definitional
computation rule.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Shared.Einstein

universe u v w

/-- A representation of `x` as a weighted finite type. -/
def Rep {R : Type u} [CommSemiring R] (X : Type v) (f : X → R) (x : R) : Prop :=
  ∃ _ : Fintype X, x = ∑ i, f i

variable (R : Type u) [CommSemiring R]

theorem repAtom (x : R) : Rep Unit (fun _ => x) x := ⟨inferInstance, by simp⟩

theorem repMul
    (X : Type v) (f : X → R) (x : R) (hx : Rep X f x)
    (Y : Type w) (g : Y → R) (y : R) (hy : Rep Y g y) :
    Rep (X × Y) (fun p => f p.1 * g p.2) (x * y) := by
  obtain ⟨_, rfl⟩ := hx
  obtain ⟨_, rfl⟩ := hy
  exact ⟨inferInstance, by rw [Fintype.sum_prod_type, Fintype.sum_mul_sum]⟩

theorem repGuard
    (p : Prop) [Decidable p]
    (X : Type v) (f : X → R) (x : R) (hx : Rep X f x) :
    Rep ({_z : X // p}) (fun t => f t.val) (if p then x else 0) := by
  obtain ⟨_, rfl⟩ := hx
  refine ⟨inferInstance, ?_⟩
  split
  · rename_i hp
    exact (Fintype.sum_equiv (Equiv.subtypeUnivEquiv (fun _ => hp)) _ _ (fun _ => rfl)).symm
  · rename_i hp
    have : IsEmpty {_z : X // p} := ⟨fun t => hp t.property⟩
    simp

theorem repSumUniv
    (I : Type v) [Fintype I]
    (X : I → Type w) (f : ∀ i, X i → R) (x : I → R)
    (hx : ∀ i, Rep (X i) (f i) (x i)) :
    Rep (Sigma X) (fun p => f p.1 p.2) (∑ i, x i) := by
  obtain ⟨_, h⟩ := Classical.axiomOfChoice hx
  exact ⟨inferInstance, by simp_rw [Fintype.sum_sigma, h]⟩

theorem repSum
    (I : Type v) (s : Finset I)
    (X : I → Type w) (f : ∀ i, X i → R) (x : I → R)
    (hx : ∀ i, Rep (X i) (f i) (x i)) :
    Rep (Σ i : {j // j ∈ s}, X i.val) (fun p => f p.1.val p.2) (∑ i ∈ s, x i) := by
  rw [← Finset.sum_attach]
  exact repSumUniv R s (fun i => X i.val) (fun i => f i.val) (fun i => x i.val) (fun i => hx i.val)

/-- A chosen partner of `a`, satisfying the graph condition. -/
structure RightPartner (X : Type v) (Y : Type w) (G : (X → Y → Prop) → Prop) (a : X) where
  b : Y
  spec : ∀ p, G p → p a b

structure LeftPartner (X : Type v) (Y : Type w) (G : (X → Y → Prop) → Prop) (b : Y) where
  a : X
  spec : ∀ p, G p → p a b

/-- Reduction of a contraction identity to a bijection certificate. -/
theorem certify
    (X : Type v) (f : X → R) (x : R) (hx : Rep X f x)
    (Y : Type w) (g : Y → R) (y : R) (hy : Rep Y g y)
    (G : (X → Y → Prop) → Prop)
    (F : ∀ a, RightPartner X Y G a)
    (B : ∀ b, LeftPartner X Y G b)
    (lawF : G fun a b => (F a).b = b)
    (lawB : G fun a b => (B b).a = a)
    (wt : G fun a b => f a = g b) :
    x = y := by
  obtain ⟨_, rfl⟩ := hx
  obtain ⟨_, rfl⟩ := hy
  let e : X ≃ Y :=
    { toFun := fun a => (F a).b
      invFun := fun b => (B b).a
      left_inv := fun a => (F a).spec _ lawB
      right_inv := fun b => (B b).spec _ lawF }
  exact Fintype.sum_equiv e f g (fun a => (F a).spec _ wt)

/- ### Helpers for the dependent eliminator -/

/-- Opposite-orientation analogue of Eq.rec. -/
def recLeft (A : Sort v) (a : A) (motive : (b : A) → b = a → Sort u) (h : motive a rfl)
    (b : A) (e : b = a) : motive b e :=
  Eq.rec (motive := fun x h => motive x h.symm) h e.symm

theorem fstEq (A : Type v) (B : Type w) (a b : A × B) (h : a = b) : a.1 = b.1 :=
  congrArg Prod.fst h

theorem sndEq (A : Type v) (B : Type w) (a b : A × B) (h : a = b) : a.2 = b.2 :=
  congrArg Prod.snd h

/- ### AC with unit

To verify a permutation of factors, recursively divide at a median rank,
splitting both products by these lemmas.
-/

theorem swap (x y : R) : x * y = y * x := mul_comm _ _

theorem splitLeftLow (x y c d : R) (h : y = c * d) :
    x * y = (x * c) * d := by rw [h, mul_assoc]

theorem splitLeftHigh (x y c d : R) (h : y = c * d) :
    x * y = c * (x * d) := by rw [h, mul_left_comm]

theorem splitRightLow (x y a b : R) (h : x = a * b) :
    x * y = (a * y) * b := by rw [h, mul_right_comm]

theorem splitRightHigh (x y a b : R) (h : x = a * b) :
    x * y = a * (b * y) := by rw [h, mul_assoc]

theorem splitBoth (x y a b c d : R) (hx : x = a * b) (hy : y = c * d) :
    x * y = (a * c) * (b * d) := by rw [hx, hy, mul_mul_mul_comm]

theorem splitCheck (x y a b c d : R) (hx : x = a * b) (hy : y = c * d)
    (h1 : a = c) (h2 : b = d) : x = y := by rw [hx, hy, h1, h2]

theorem collapseL (x y c : R) (hx : x = 1) (hy : y = c) : x * y = c := by rw [hx, hy, one_mul]

theorem collapseR (x y c : R) (hx : x = c) (hy : y = 1) : x * y = c := by rw [hx, hy, mul_one]

omit [CommSemiring R] in
theorem collapseCheck (x y c : R) (hx : x = c) (hy : y = c) : x = y := hx.trans hy.symm

end OAI.NumberTheory.Transcendence.Shared.Einstein
