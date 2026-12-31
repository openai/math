module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal

/-! The detection lemma used in Transplant.

Kernel invariance can be checked on a positive grid of just one side.
We formulate with a booth, but only require its screen and price to meet
the Projects condition, not goodness through wires or spectators.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency
open Pair
open scoped Ac
set_option autoImplicit false

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S] {x : Hall.{1} S}

/-- All atom views cohomological with length controlled by price. -/
structure Controlled (x : Hall.{1} S) (P : Price x.cat) : Prop where
  cohom (i : x.ix) : (x.view i).Cohom
  bound (i : x.ix) : ∃ C : ℝ, ∀ a : x.cat,
    len x.coeff (x.view i (x.cat.pack a)) ≤ C * P.mass a

def Preserves {Y : S} (i : x.ix) (δ : IsoA (x.w Y) (x.w Y))
    (K : Sb (x.wire i ⊗ₒ Y)) : Prop :=
  ((x.atom i).output δ.hom ≫ₐ ((x.atom i).run Y).inv).push (x.real.sub K) = x.real.sub K

class DetectAPI : Prop where
  propagate {S : Ac.{0}} [Tensor S] [Abel S] [Measured S] [TensorMeasured S]
    {x y : Hall.{1} S} {M : Type} [GeneralizedBooleanAlgebra M]
    {c : Deal x y M} {bank : Bank S} (h : c.Good bank)
    (b : Booth x) (p : b.screen.Projects b.price)
    (cost : Controlled x b.price)
    (j : y.ix)
    (δ : IsoA (x.w (y.wire j)) (x.w (y.wire j)))
    (screen : ∀ l m, Preserves (b.idx l) δ (c.ker (b.idx l) j m)) :
    ∀ i m, Preserves i δ (c.ker i j m)

end OAI.NumberTheory.Langlands.LatticeModifications.Currency
