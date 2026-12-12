module

public import OAI.NumberTheory.Vojta.Unbounded.Switch.AlgebraicIndependence

/-!
# Generating transformations

Main (lines 3262ff), with some generator restriction as in `Generated`.
Realizing shears and other transformations by sequences of moves of bounded level,
tracking the determinant factors needed for generated chart expressions.
-/

public section

namespace OAI.NumberTheory.Vojta.Unbounded.Switch

open Function Polynomial

variable {I K : Type} [Field K] [CharZero K] [DecidableEq I]
variable {x y z : I → K} {i j : I} {d : K} {m n : ℕ}

/-- A chain of moves of level at most `n`, with cumulative determinant factor. -/
inductive Link (n : ℕ) : (I → K) → (I → K) → K → Prop
  | refl (x : I → K) : Link n x x 1
  | move {m : ℕ} {x y : I → K} {d : K} (h : Move x y d m) (le : m ≤ n) : Link n x y d
  | trans {x y z : I → K} {d e : K} :
      Link n x y d → Link n y z e → Link n x z (d * e)

lemma Move.link (h : Move x y d n) : Link n x y d :=
  .move h le_rfl

lemma Link.mono (h : Link m x y d) (le : m ≤ n) : Link n x y d := by
  induction h with
  | refl => exact .refl _
  | move h le' => exact .move h (le'.trans le)
  | trans _ _ ih jh => exact .trans ih jh

lemma Link.ai (h : Link n x y d) (hx : AlgebraicIndependent ℚ x) :
    AlgebraicIndependent ℚ y := by
  induction h with
  | refl => exact hx
  | move h => exact h.ai hx
  | trans _ _ ih jh => exact jh (ih hx)

lemma Link.ne_zero (h : Link n x y d) (hx : AlgebraicIndependent ℚ x) : d ≠ 0 := by
  induction h with
  | refl => exact one_ne_zero
  | move h => exact h.ne_zero hx
  | trans h _ ih jh => exact mul_ne_zero (ih hx) (jh (h.ai hx))

lemma Link.gen [Fintype I] (h : Link n x y d) {j : K} {l : Multiset ℕ} (hy : Generated y j l) :
    ∃ k : Multiset ℕ, (∀ i ∈ k, i ≤ n) ∧ Generated x (d * j) (k + l) := by
  induction h generalizing j l with
  | refl => exact ⟨0, by simp, by simpa⟩
  | @move m _ _ _ h le =>
    exact ⟨{m}, by simpa, by simpa using Generated.step h hy⟩
  | trans _ _ ih jh =>
    obtain ⟨k₂, le₂, h₂⟩ := jh hy
    obtain ⟨k₁, le₁, h₁⟩ := ih h₂
    refine ⟨k₁ + k₂, fun i hi ↦ ?_, by rwa [add_assoc, mul_assoc]⟩
    exact (Multiset.mem_add.mp hi).elim (le₁ i) (le₂ i)

lemma link_add_rat (x : I → K) (i : I) (a : ℚ) :
    Link 1 x (update x i (x i + a)) 1 := by
  have h := (Move.reflect (x := x) i 0).link.trans (Move.reflect i (a / 2)).link
  simpa [mul_div_cancel₀, add_comm] using h

lemma link_div (hx : AlgebraicIndependent ℚ x) (hne : i ≠ j) :
    Link 1 x (update x i (x i / x j)) (x j)⁻¹ := by
  have e : (-1 / x j ^ 3) * (-1 / (x j)⁻¹ ^ 2) = (x j)⁻¹ := by
    field_simp [hx.ne_zero]
  have h := (Move.pair (x := x) j i hne.symm).link.trans (Move.invert j).link
  simpa only [update_of_ne hne.symm, update_self, inv_inv, update_comm hne, update_idem,
    update_eq_self, e] using h

lemma link_mul (hx : AlgebraicIndependent ℚ x) (hne : i ≠ j) :
    Link 1 x (update x i (x i * x j)) (x j) := by
  have e : (-1 / x j ^ 2) * (-1 / (x j)⁻¹ ^ 3) = x j := by
    field_simp [hx.ne_zero]
  have h := (Move.invert (x := x) j).link.trans (Move.pair j i hne.symm).link
  simpa only [update_of_ne hne, update_self, div_inv_eq_mul, inv_inv, update_idem, update_eq_self,
    e] using h

lemma link_mul_sub (hne : i ≠ j) (c : ℚ) (hx : AlgebraicIndependent ℚ x) :
    Link 1 x (update x i (x i * (x j - c))) (x j - c) := by
  have h := link_add_rat x j (-c)
  have h' := (h.trans (link_mul (h.ai hx) hne)).trans (link_add_rat _ j c)
  simpa [update_of_ne, hne, hne.symm, update_comm hne, sub_eq_add_neg] using h'

/-- A polynomial shear can be built at level one. In the induction,
to multiply the shear parameter by another variable, conjugate by
division by that variable. -/
lemma link_shear (hx : AlgebraicIndependent ℚ x) {r : K} (hr : r ∈ others x i) :
    Link 1 x (update x i (x i + r)) 1 := by
  let rest (x : I → K) (j : {j // j ≠ i}) := x j
  have rest_u (x : I → K) (t : K) : rest (update x i t) = rest x :=
    funext fun j ↦ update_of_ne j.prop _ _
  rw [others, Set.image_eq_range, Algebra.adjoin_range_eq_range_aeval] at hr
  replace hr : ∃ p, MvPolynomial.aeval (R := ℚ) (rest x) p = r := hr
  obtain ⟨p, rfl⟩ := hr
  induction p using MvPolynomial.induction_on generalizing x with
  | C c =>
    rw [MvPolynomial.aeval_C]
    exact link_add_rat x i c
  | add p q ih jh =>
    have h := ih hx
    simpa only [map_add, rest_u, update_self, add_assoc, one_mul, update_idem] using
      h.trans (jh (h.ai hx))
  | mul_X p j ih =>
    have h := link_div hx j.prop.symm
    have h' := h.trans (ih (h.ai hx))
    rw [map_mul, MvPolynomial.aeval_X]
    simpa only [rest_u, update_self, update_of_ne j.prop, update_idem, mul_one,
      inv_mul_cancel₀ (hx.ne_zero j), add_mul, div_mul_cancel₀ _ (hx.ne_zero j)] using
      h'.trans (link_mul (h'.ai hx) j.prop.symm)

lemma link_monic (hx : AlgebraicIndependent ℚ x) (i : I) (p : K[X])
    (hm : p.Monic) (hd : 1 ≤ p.natDegree) (hc : ∀ n, p.coeff n ∈ others x i) :
    Link p.natDegree x (update x i (p.eval (x i))) ((derivative p).eval (x i)) := by
  rcases hd.eq_or_lt with he | he
  · rw [← he, hm.eq_X_add_C he.symm]
    simpa using link_shear hx (hc 0)
  · exact (Move.monic i p hm he hc).link

end OAI.NumberTheory.Vojta.Unbounded.Switch
