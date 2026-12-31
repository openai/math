module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Geo

import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Transporting scalar formulas between era stations

`Formula x q f α`: on ships (swells) of width q, any charge,
the statistic f is α times meal length.

The transport principle `formula_iff`:
to move an identity along a bridge from an old to a new station,
in either direction, it suffices that the statistics be invariant:
* under positive-charge change of ship at either station (in particular,
zero at zero meal length is supplied separately);
* on ships reprinted directly from old to new station at spots.

The reason is that we can realize any charge on either side by a pair
of ships related this way. This works even though charge may have to
change.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus

open PIT Supply Emission Tide
open scoped Ac

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I J Z : Type} {x : Lot K I} {y : Lot K J}


def Formula (x : Lot K I) (q : Qty) (f : Batch x.M.N → ℝ) (α : ℝ) : Prop :=
  ∀ {a w d c}, Ship x q a w d c → f a = len _ (meal x.U x.v.lamp a) * α

structure Regular (x : Lot K I) (q : Qty) (f : Batch x.M.N → ℝ) : Prop where
  small {a} : len _ (meal x.U x.v.lamp a) = 0 → f a = 0
  same {a a' w w' d d' c} : Ship x q a w d c → Ship x q a' w' d' c → 0 < c → f a = f a'

variable (X : Geo x)
variable {q : Qty} {f : Batch x.M.N → ℝ} {α : ℝ}


theorem formula_iff_unit :
    Formula x q f α ↔
      ∀ {a w d c}, Ship x q a w d c → f a = c * (X.vol q * α) := by
  constructor
  · intro h a w d c s
    rw [h s, X.worth.price s, mul_assoc]
  · intro h a w d c s
    rw [h s, X.worth.price s, mul_assoc]

include X

theorem Regular.formula (r : Regular x q f)
    (supply : White x q → ∀ c : ℝ, 0 < c →
      ∃ a w d, Ship x q a w d c ∧ f a = len _ (meal x.U x.v.lamp a) * α) :
    Formula x q f α := by
  intro a w d c s
  by_cases p : 0 < c
  · obtain ⟨b,_,_,t,h⟩ := supply s.white c p
    rw [r.same s t p, h, X.worth.price t, X.worth.price s]
  · have h := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp p) (X.pos s.white).le
    have e := le_antisymm ((X.worth.price s).le.trans h) ((len _).nonneg _)
    rw [r.small e, e, zero_mul]

theorem Formula.unique (h : White x q) {β} (f₁ : Formula x q f α) (f₂ : Formula x q f β) :
    α = β := by
  obtain ⟨_, ex⟩ := X.stores
  obtain ⟨_,rfl,_,_,s⟩ := ex _ h 1 zero_lt_one
  refine mul_left_cancel₀ ?_ ((f₁ s).symm.trans (f₂ s))
  rw [X.worth.price s, one_mul]
  exact (X.pos h).ne'


variable (Y : Geo y) {B : Bight x y} (G : Bridge B)
variable {g : Batch y.M.N → ℝ}
include Y G

theorem formula_iff (h : White x q) (r : Regular x q f) (r' : Regular y q g)
    (pass : ∀ {a w d c b i}, Ship x q a w d c → 0 < c → B.spots a b i → f a = g b) :
    Formula x q f α ↔ Formula y q g α := by
  constructor
  · intro hf
    refine r'.formula Y fun _ c cp => ?_
    obtain ⟨_, ex⟩ := G.stores X Y
    obtain ⟨t,_,pos,rfl,_,_,s,u⟩ := ex _ h _ cp
    obtain ⟨i, spot⟩ := G.base t (X.sound s)
    refine ⟨_,_,_,u, ?_⟩
    rw [← pass s pos spot, hf s, G.lengths i]
  · intro hg
    refine r.formula X fun _ c cp => ?_
    obtain ⟨_, ex⟩ := X.stores
    obtain ⟨t,rfl,_,_,s⟩ := ex _ h _ cp
    obtain ⟨i, spot⟩ := G.base t (X.sound s)
    refine ⟨_,_,_,s, ?_⟩
    rw [pass s cp spot, hg (G.float X Y s), G.lengths i]

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus
