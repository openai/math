module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Encoder.Clock
public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Work
public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Block.Price

/-!
# Corner movements at working blocks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction

open Finset
open scoped BigOperators

/-! Corner symmetry -/

def flip (J : Type*) : (J → Bool) ≃ (J → Bool) where
  toFun ξ j := !(ξ j)
  invFun ξ j := !(ξ j)
  left_inv ξ := by ext; simp
  right_inv ξ := by ext; simp

lemma corner_flip {J : Type*} (ξ : J → Bool) : corner (flip J ξ) = -corner ξ := by
  ext j
  simp only [corner, flip, Equiv.coe_fn_mk, Pi.neg_apply]
  rcases Bool.eq_false_or_eq_true (ξ j) with h | h <;> simp [h]

lemma expect_corner_ge {J : Type*} [Fintype J] [DecidableEq J]
    (f : (J → ℝ) → ℝ) (a : ℝ) (h : ∀ x, InCube x → 2 * a ≤ f x + f (-x)) :
    a ≤ 𝔼 ξ, f (corner ξ) := by
  have t : (𝔼 _ : J → Bool, 2 * a) ≤ 𝔼 ξ, (f (corner ξ) + f (corner (flip J ξ))) :=
    expect_le_expect (fun ξ _ => by rw [corner_flip]; exact h _ (corner_inCube _))
  rw [Fintype.expect_const, expect_add_distrib, Fintype.expect_equiv (flip J) _
    (fun ξ => f (corner ξ)) (fun _ => rfl)] at t
  linarith


namespace Block

open CategoryTheory.Langlands
open scoped Ac
variable {C D M : Ac.{0}} [Tensor C] [Tensor D]
    [Abel C] [Abel D] [Abel M] [Measured D] [LengthComplete D]
    {W : Backstage C M} {f : TFun C D}
variable {J L I : Type} [Fintype J] [Fintype I]

abbrev base (X : Block W f I) (B : Book M J L) (q : Params) :=
  X.price (B.resting q) q.R

abbrev turn (X : Block W f I) (B : Book M J L) (q : Params) (s : I → Dial L) (x) :=
  X.price (B.rates q s x) q.R

lemma turn_zero (X : Block W f I) (B : Book M J L) (q : Params) (s) :
    X.turn B q s 0 = X.base B q := by
  rw [turn, B.rates_zero]

lemma Fair.gross_price [TensorExact C] {X : Block W f I} {d : I → M → ℝ} {R : ℝ}
    (h : X.Fair d R) {G} (hg : Score.L1 G) :
    gross (X.price d R) G = gross (X.barrier (R^8)) G + gross (X.fees d R) G :=
  h.barrier.regular.gross_add h.regular hg

namespace Works

variable {X : Block W f I} {B : Book M J L} {q : Params} [TensorExact C]


lemma earn_turn (h : X.Works B q) (s) {x} (hx : InCube x) (F)
    {G} (hg : Score.L1 G) :
    2 * earn (X.base B q) F G ≤
      earn (X.turn B q s x) F G + earn (X.turn B q s (-x)) F G := by
  have a := div_le_div_of_nonneg_right (h.collect_mid s hx hg)
    (rk_nonneg (⊤ : Sb X.out))
  rw [add_div, mul_div_assoc] at a
  unfold earn base turn
  rw [h.rest.gross_price hg, (h.spin s hx).gross_price hg, (h.spin s hx.neg).gross_price hg]
  unfold gross
  linarith only [a]

lemma top_corner [DecidableEq J] (h : X.Works B q) (s) :
    X.base B q ⊤ ≤ 𝔼 ξ, X.turn B q s (corner ξ) ⊤ := by
  refine expect_corner_ge (fun x => X.turn B q s x ⊤) _ fun x hx => ?_
  unfold base turn
  rw [h.rest.price_top, (h.spin s hx).price_top, (h.spin s hx.neg).price_top]
  exact le_of_eq (h.fees_total s hx)

lemma earn_corner [DecidableEq J] (h : X.Works B q) (s) (F)
    {G} (hg : Score.L1 G) :
    earn (X.base B q) F G ≤ 𝔼 ξ, earn (X.turn B q s (corner ξ)) F G :=
  expect_corner_ge (fun x => earn (X.turn B q s x) F G) _
    (fun _ hx => h.earn_turn s hx F hg)

end Works
end Block

end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction
