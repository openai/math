module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Defs
public import OAI.NumberTheory.Langlands.Price.RCostDef
import OAI.NumberTheory.Langlands.Price.RankNull

/-!
# Low convergence needed for trees

For seed sequences with the width and degree bounds, rank-nullity
already implies low-nullity.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tree.Background

open ArithmeticGeometry.Langlands

open CategoryTheory UpperHalfPlane Filter

variable {S : Type} {w : S → ℝ} {V : Ac.{0}}
  {X : Node w V} {Seed : ℝ → X.Act → Prop} {d : ℕ}

/-- Fixing the price, one lower bound works for all the raw approximants.
Invoke on the generated class of seed objects to avoid details of
complexes. -/
private theorem raw_high (boxes : ∃ b, X.Boxes d b)
    (positive : ∀ {a A} s, Seed a A → 0 < a + w s → X.Pure s A)
    (z : ℍ) (c : ℝ) : ∃ p, ∀ A, X.Raw Seed c A → (X.P z).High p A := by
  obtain ⟨b, boxes⟩ := boxes
  obtain ⟨t, ht, he⟩ := boxes.recover_lower z (c + 1) one_pos one_pos
  refine ⟨-1 - (d * (1 - Slot.angle z (c+1)) + 1), fun A hA => ?_⟩
  induction hA with
  | @seed a A ha hA =>
    have hp := he A (-1) le_rfl (fun s hs =>
      (X.Q.mass_of_isZero (X.Q.lower_zero ((positive s hA
        (by linarith only [ha, (abs_lt.mp (ht s hs)).1])).1 (by norm_num)))).le)
    rw [mul_zero] at hp
    exact ((X.P z).cut _ _).high_iff.mpr ((X.P z).mass_eq_zero_iff.mp
      (hp.antisymm ((X.P z).mass_nonneg _)))
  | zero h => exact (X.P z).high_zero _ h
  | ext t _ _ h h' => exact (X.P z).high_ext t h h'
  | susp s _ h => exact (X.P z).high_shift s h (le_add_of_nonneg_right zero_le_one)

theorem basis_of_rank [Abel V] [Measured V]
    (boxes : ∃ b, X.Boxes d b)
    (h : X.Q.Zeroth X.H)
    (positive : ∀ {a A} s, Seed a A → 0 < a + w s → X.Pure s A)
    (approx : ∀ {c x} {z : ℍ} {E}, -z.re < x → x < c →
      d * Slot.angle z x < 1/2 → (X.P z).High (-1/3) E →
      ∃ P Q : ℕ → X.Act, (∀ i, X.Raw Seed c (P i)) ∧
        (∀ i, X.Act.ext (P i) E (Q i)) ∧ (X.P z).RankNull atTop Q) :
    X.Basis Seed d := by
  refine ⟨boxes, h, positive, ?_⟩
  intro c x z E hz hc ha hE ε hε
  obtain ⟨P, Q, hp, he, hq⟩ := approx hz hc ha hE
  obtain ⟨p, b⟩ := raw_high boxes positive z c
  have w (i) := (X.P z).cut 1 (Q i)
  have hd := (hq.cut w).2.mass ⟨min (-1/3) p, 1, fun i =>
    ⟨(w i).high_B ((X.P z).high_right (he i)
      ((X.P z).high_mono hE (min_le_left ..)) (b _ (hp i))
      ((min_le_right ..).trans (le_add_of_nonneg_right zero_le_one))),
      (w i).low⟩⟩
  obtain ⟨i, hi⟩ := (hd.eventually (gt_mem_nhds hε)).exists
  exact ⟨_, _, he i, hp i, hi.le⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Tree.Background
