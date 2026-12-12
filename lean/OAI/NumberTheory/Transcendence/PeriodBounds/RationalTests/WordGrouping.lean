module

public import OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.TestConsequence

/-!
## Word grouping tools

Further statements for *Arithmetic estimates* Appendix A.
Adapted material: from Strike, Glass, Schanuel.ThermalPrice Words.

* L2806–14: grouping estimate
* L3073–9: identifying type groups (product with shared label)
  and type estimate
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.Tub

open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel ThermalPrice ExactCosts HeightBound Arith
open scoped Classical Matrix Kronecker

variable {K : Type} [Field K]
variable {I X Y Z : Type}

abbrev strand (x : I → X → K) {n : ℕ} (f : Fin n → I) :=
  tpi (fun j => x (f j))

def strandSum [Fintype I] (x : I → X → K) {n : ℕ} (a : I → Fin (n+1)) :=
  ∑ g : {g // wordType g = a}, strand x g.val

/-- Align g to f: permute letters, same permutation at every site. -/
def Aligns (L : Layout Plane X) (x : I → X → K)
    {n : ℕ} (f g : Fin n → I) (e : Equiv.Perm (Fin n → X)) : Prop :=
  (∃ p : Equiv.Perm (Fin n), (∀ j, g (p j) = f j) ∧ ∀ j, e j = j ∘ p) ∧
  (L.pow n).Local (L.pow n) e ∧
  ∀ j, strand x g j = strand x f (e j)

section
variable [Fintype I] (u : Finset Plane) (L : Layout Plane X)

/-- For blocks of type z up to local permutation, how the
sum embeds in z times a label. -/
def Padding (x : I → X → K) (z : X → K) : Prop :=
  ∀ (e : I → Equiv.Perm X) (_loc : ∀ i, L.Local L (e i))
    (_eq : ∀ i j, x i j = z (e i j))
    (d : u → X → I)
    (_ld : ∀ a, L.At a.val (d a))
    (_read : ∀ a i j, x i j ≠ 0 → d a j = i),
    let target := tmul z (shared u I K)
    ∃ f : X → X × (u → I),
      (∀ j (a : u), L.rel a.val (f j).1 (e (d a j) j)) ∧
      (∀ j a, (f j).2 a = d a j) ∧
      L.Local (L.prod (sh u I)) f ∧ Function.Injective f ∧
      ∑ i, x i = target ∘ f ∧
      (∀ k ∉ Set.range f, target k = 0)
end

/-- Word calculus. `padding` is the reordering principle;
using `align` on the words of a given type gives L3073–7. -/
structure Shapes (K : Type) [Field K] : Prop where
  expand {I X : Type} [Fintype I] (x : I → X → K) (n : ℕ) :
    tpow (∑ i, x i) n = ∑ f, strand x f
  align {I X : Type} (L : Layout Plane X) (x : I → X → K)
      {n : ℕ} {f g : Fin n → I} :
    wordType f = wordType g → ∃ e, Aligns L x f g e
  padding {I X : Type} [Fintype I]
      {u : Finset Plane} {L : Layout Plane X} :
    u.Nonempty → L.supp ⊆ u → ∀ (x : I → X → K) z, Padding u L x z

variable [NumberField K]
variable {s u : Finset Plane}
variable (B : ConicProfile K) (v : Place K) (t : ℝ)

/-- Type sandwich for any admissible price. -/
def Sandwich [Fintype I] [Finite X] [Nonempty X]
    (p : Ad B v t s)
    (L : Layout Plane X) (x : I → X → K) (n : ℕ) : Prop :=
  let z (a : I → Fin (n+1)) := p.val.ρ (L.pow n) (strandSum x a)
  let y := p.val.ρ L (∑ i, x i)
  (∀ a, z a ≤ y ^ n) ∧
  (y ^ n) ^ (width s + t)⁻¹ ≤ ∑ a, z a ^ (width s + t)⁻¹

def Reorder : Prop :=
  (∀ (K : Type) [Field K], Shapes K) ∧
  (∀ {K : Type} [Field K] [NumberField K]
    (B : ConicProfile K) (v : Place K) (t : ℝ), 0 < t →
    ∀ {s u : Finset Plane}, u ⊆ s → u.Nonempty →
    ∀ (p : Ad B v t s)
    {I X : Type} [Fintype I] [Finite X] [Nonempty X]
    (L : Layout Plane X), L.supp ⊆ u →
    ∀ {x : I → X → K}, OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.RespectsBlockDecomposition u L x →
    ∀ n, Sandwich B v t p L x n)

/-- Grouping estimate. -/
structure Estimates [Fintype I] [Fintype X] [Nonempty X]
    (s : Finset Plane) (L : Layout Plane X) (x : I → X → K) (n : ℕ) : Prop where
  same {f g : Fin n → I} :
    wordType f = wordType g →
      B.ρ (L.pow n) (strand x f) = B.ρ (L.pow n) (strand x g) ∧
      F v (strand x f) = F v (strand x g)
  bound (f : Fin n → I) :
    cap B v t (L.pow n) (strandSum x (wordType f)) ≤
      (Fintype.card (Profile.fiber f) : ℝ) ^ (width s + t) *
      cap B v t (L.pow n) (strand x f)
  soft :
    let w := width s + t
    (∑ f : Fin n → I, cap B v t (L.pow n) (strand x f) ^ w⁻¹) =
    (∑ i, cap B v t L (x i) ^ w⁻¹) ^ n
  part (f : Fin n → I) :
    let w := width s + t
    Fintype.card (Profile.fiber f) *
      cap B v t (L.pow n) (strand x f) ^ w⁻¹ ≤
        ∑ g : Fin n → I, cap B v t (L.pow n) (strand x g) ^ w⁻¹

def GroupBound : Prop :=
  ∀ {K : Type} [Field K] [NumberField K]
    (B : ConicProfile K) (v : Place K) (t : ℝ), 0 < t →
    ∀ (s : Finset Plane)
    {I X : Type} [Fintype I] [Fintype X] [Nonempty X]
    (L : Layout Plane X), L.supp ⊆ s →
    ∀ (x : I → X → K) n, Estimates B v t s L x n

end OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.Tub
