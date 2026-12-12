module

public import Mathlib.Analysis.Complex.Circle

/-!
The wall relations for strings of two or three weights imply propagation of vanishing
between sectors.
-/

namespace OAI

@[expose] public section
noncomputable section

namespace Yamabe.TorusCap.CharacterProduct

open scoped ComplexConjugate

variable {κ : ℂ}

def anti (hκ : κ ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  ((ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 κ hκ)).restrictScalars ℝ).trans
    (Complex.conjCLE.trans (ContinuousLinearEquiv.neg ℝ))

theorem anti_apply (hκ : κ ≠ 0) (w : ℂ) :
    anti hκ w = -conj (κ * w) := by
  rw [mul_comm κ]
  rfl

theorem anti_equiv (hκ : κ ≠ 0) (w : ℂ) (a b : Circle) (h : b * a = 1) :
    anti hκ ((a : ℂ) * w) = (b : ℂ) * anti hκ w := by
  rw [anti_apply, anti_apply, mul_left_comm, map_mul]
  rw [show b = a⁻¹ from eq_inv_of_mul_eq_one_left h, Circle.coe_inv_eq_conj, mul_neg]

private theorem rotation {z w : ℂ} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (h : (1 - t) • z = t • conj w) : 0 ≤ (w * z).re := by
  rcases ht.2.eq_or_lt with rfl | hlt
  · have : w = 0 := by simpa using h.symm
    simp [this]
  · apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hlt)
    calc (0 : ℝ) ≤ t * Complex.normSq w := mul_nonneg ht.1 (Complex.normSq_nonneg w)
      _ = (t • (Complex.normSq w : ℂ)).re := by simp
      _ = ((1 - t) • (w * z)).re := by
            rw [← Complex.mul_conj, ← mul_smul_comm, ← h, mul_smul_comm]
      _ = _ := by simp

theorem rotation_nonneg (hκ : κ ≠ 0) (z x y : ℂ)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (h : (1 - t) • z + t • anti hκ (x * y) = 0) :
    0 ≤ (κ * z * x * y).re := by
  rw [show κ * z * x * y = κ * (x * y) * z by ac_rfl]
  apply rotation ht
  rw [anti_apply, smul_neg, ← sub_eq_add_neg, sub_eq_zero] at h
  exact h

end Yamabe.TorusCap.CharacterProduct

/-!
## Swap one edge coordinate

In the equation target we have n+1 additional complex equations;
swap equation j with the last one.
-/

namespace Yamabe.TorusCap.CharacterProduct

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}

abbrev Target (Y : Type) (n : ℕ) := (Y × (Fin n → ℂ)) × ℂ

section

variable (j : Fin n)

def smoothWithinAt (x : Target Y n) : Target Y n :=
  ((x.1.1, fun i => if i = j then x.2 else x.1.2 i), x.1.2 j)

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
theorem smoothWithinAt_smoothWithinAt (x : Target Y n) : smoothWithinAt j
    (smoothWithinAt j x) = x := by
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · funext i
    by_cases he : i = j <;> simp only [smoothWithinAt, he, ↓reduceIte]
  · simp only [smoothWithinAt, ↓reduceIte]

omit [NormedSpace ℝ Y] in
theorem smoothWithinAt_continuous : Continuous (smoothWithinAt (Y := Y) j) := by
  refine (continuous_fst.fst.prodMk ?_).prodMk
    ((continuous_apply j).comp continuous_fst.snd)
  apply continuous_pi
  intro i
  change Continuous (fun x : Target Y n => if i = j then _ else _)
  split
  · exact continuous_snd
  · exact (continuous_apply i).comp continuous_fst.snd

def swap : Target Y n ≃L[ℝ] Target Y n where
  toFun := smoothWithinAt j
  invFun := smoothWithinAt j
  left_inv := smoothWithinAt_smoothWithinAt j
  right_inv := smoothWithinAt_smoothWithinAt j
  continuous_toFun := smoothWithinAt_continuous j
  continuous_invFun := smoothWithinAt_continuous j
  map_add' x y := by
    refine Prod.ext (Prod.ext rfl ?_) rfl
    funext i
    simp only [smoothWithinAt, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    split <;> rfl
  map_smul' r x := by
    refine Prod.ext (Prod.ext rfl ?_) rfl
    funext i
    simp only [smoothWithinAt, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply]
    split <;> rfl

/-- Criterion matching two points under swap. -/
theorem swap_eq (x y : Target Y n)
    (hy : x.1.1 = y.1.1)
    (hd : ∀ i, i ≠ j → x.1.2 i = y.1.2 i)
    (hj : x.2 = y.1.2 j)
    (he : x.1.2 j = y.2) : swap j x = y := by
  refine Prod.ext (Prod.ext hy ?_) he
  funext i
  change (if i = j then x.2 else _) = _
  split
  · subst i; exact hj
  · exact hd _ ‹_›

theorem swap_coord (x : Target Y n) {i : Fin n} (hi : i ≠ j) :
    (swap j x).1.2 i = x.1.2 i :=
  ite_eq_right hi

theorem swap_coord_j (x : Target Y n) : (swap j x).1.2 j = x.2 :=
  ite_eq_left rfl

theorem swap_last (x : Target Y n) : (swap j x).2 = x.1.2 j := rfl

end

end Yamabe.TorusCap.CharacterProduct

/-!
## Propagation on the slot path

Each vertex (slot) carries a degree, as does each edge between consecutive slots.
Given local equations relating vertices to incident edges, eliminate the edge terms.
-/

namespace Yamabe.TorusCap.CharacterProduct

variable {n : ℕ}
variable (D : Fin (n + 1) → ℤ) (B : Fin n → ℤ)

/-- Endpoint slot-edge relation. -/
def SameVanishingAndFiniteness (n : ℕ) (slot edge : ℤ) : Prop :=
  ∃ u : ℤ, slot = 2 * u ∧ edge = ((n - 1 : ℕ) : ℤ) * u

structure Identities : Prop where
  start (j : Fin n) : j.val = 0 → SameVanishingAndFiniteness n (D 0) (B j)
  finish (i : Fin n) : i.val + 1 = n → SameVanishingAndFiniteness n (D (Fin.last n)) (B i)
  middle (k : Fin (n + 1)) (i j : Fin n) :
    i.val + 1 = k.val → j.val = k.val → D k = B i + B j

variable {D B}

theorem Identities.doublet (h : Identities D B) (hn : n = 2) :
    D 0 + D 2 = 2 * D 1 := by
  subst n
  obtain ⟨u, hu, hu'⟩ := h.start 0 rfl
  obtain ⟨v, hv, hv'⟩ := h.finish 1 rfl
  change D 2 = _ at hv
  rw [hu, hv, h.middle 1 0 1 rfl rfl, hu', hv']
  omega

theorem Identities.triplet (h : Identities D B) (hn : n = 3) :
    D 0 + D 2 = D 1 + D 3 := by
  subst n
  obtain ⟨u, hu, hu'⟩ := h.start 0 rfl
  obtain ⟨v, hv, hv'⟩ := h.finish 2 rfl
  change D 3 = _ at hv
  rw [hu, hv, h.middle 1 0 1 rfl rfl, h.middle 2 1 2 rfl rfl, hu', hv']
  omega

/-- Vanishing propagates: if all other slots have degree zero, so does this one. -/
theorem Identities.zero_at (h : Identities D B) (hn : n = 2 ∨ n = 3)
    (i : Fin (n + 1)) (hz : ∀ j, j ≠ i → D j = 0) :
    D i = 0 := by
  rcases hn with rfl | rfl
  · have e := h.doublet rfl
    fin_cases i <;> simp [Fin.forall_fin_succ] at hz ⊢ <;> omega
  · have e := h.triplet rfl
    fin_cases i <;> simp [Fin.forall_fin_succ] at hz ⊢ <;> omega

end Yamabe.TorusCap.CharacterProduct

end

end

end OAI
