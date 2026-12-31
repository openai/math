module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Defs
import OAI.ArithmeticGeometry.Langlands.Slot.SlotAngle
import Mathlib.Tactic.Linarith

/-!
# Verifying the price hypothesis from the one-edge price shift

This lemma is a convenience to verify one field of the edge law
in applications. It only uses prices for T as specified in the P4
`trees:inputs` assumption (3). Regardless whether we stayed at
the old vertex or moved to the new one, after both evaluations
the result can be evaluated via T; this is why there is also
the Z slot below.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tree.Edge

open ArithmeticGeometry.Langlands

open CategoryTheory UpperHalfPlane

variable {S T R : Type} {w : S → ℝ} {v : T → ℝ} {u : R → ℝ} {V W : Ac.{0}}
  {X : Node w V} {Y : Node v W} {G : X.Act ⥤ Y.Act} {t : T}
  {c : ℝ}

/-- Establish price requirements via slot Z with shift σ (in the paper
b-2Ca). In the stay case one can take Z to be Y itself.
-/
theorem prices_of_shift
    {Z : Slot u} {d : ℕ} {b} (hb : Z.Boxes d b) (r : R)
    (H : X.Act → Z.Act)
    (ge : ∀ A p, Z.Q.Ge p ((Z.Γ r).obj (H A)) → Y.Q.Ge p ((Y.Γ t).obj (G.obj A)))
    (low : ∀ A p, Z.Q.Low p ((Z.Γ r).obj (H A)) → Y.Q.Low p ((Y.Γ t).obj (G.obj A)))
    (mass : ∀ A, Y.Q.mass ((Y.Γ t).obj (G.obj A)) = Z.Q.mass ((Z.Γ r).obj (H A)))
    {σ : ℝ} (room : c ≤ u r + σ)
    -- Some positive height h at which upper loss ≤1/6, lower loss ≤1/6 at every height.
    {h : ℝ} (hh : 0 < h)
    (shift : ∀ z z' : ℍ, z'.re = z.re + σ → z'.im = z.im →
      (∃ C : ℝ, 0 < C ∧ ∀ A, (Z.P z').mass (H A) ≤ C * (X.P z).mass A) ∧
      (∀ p A, (X.P z).Ge p A → (Z.P z').Ge (p - 1/6) (H A)) ∧
      (z.im = h → ∀ p A, (X.P z).Low p A → (Z.P z').Low (p + 1/6) (H A))) :
    Prices X Y G t c := by
  have hδ : 0 < (1:ℝ)/6 := by norm_num
  have hr := Slot.reach_pos d hδ
  constructor
  · intro x η hx hη
    have hg : 0 < u r + (-x + σ) := by linarith only [room, hx]
    obtain ⟨y, hy, hy'⟩ := exists_between (lt_min hη (div_pos hg hr))
    let z : ℍ := ⟨⟨-x, y⟩, hy⟩
    let z' : ℍ := ⟨⟨-x + σ, y⟩, hy⟩
    have hyη := lt_of_lt_of_le hy' (min_le_left ..)
    have gap : Slot.reach d (1/6) * z'.im ≤ u r + z'.re := by
      rw [mul_comm, ← le_div_iff₀ hr]
      exact le_trans hy'.le (min_le_right ..)
    obtain ⟨⟨C, hC, hC'⟩, hge, _⟩ := shift z z' rfl rfl
    obtain ⟨B, hB, hB'⟩ := hb.eval_cost z' r
    refine ⟨z, B*C, neg_neg x, hyη, mul_pos hB hC, ?_, ?_⟩
    · intro p A hA
      apply ge
      intro a ha
      exact hb.eval_ge r (hge _ _ hA)
        (by linarith only [ha, Slot.angle_small hδ gap])
    · intro A
      rw [mass, mul_assoc]
      exact (hB' _).trans (mul_le_mul_of_nonneg_left (hC' _) hB.le)
  · let a := -(Slot.reach d (1/6) * h + u r + σ)
    let z : ℍ := ⟨⟨a, h⟩, hh⟩
    let z' : ℍ := ⟨⟨a + σ, h⟩, hh⟩
    have gap : Slot.reach d (1/6) * z'.im ≤ -(u r + z'.re) := by
      change Slot.reach d (1/6) * h ≤ -(u r + (a + σ))
      unfold a
      linarith only
    refine ⟨z, fun p A hA => low _ _ ?_⟩
    have hlow := (shift z z' rfl rfl).2.2 rfl
    exact Z.Q.low_mono (hb.eval_low r (hlow _ _ hA))
      (by linarith only [Slot.complement_small hδ gap])

end OAI.NumberTheory.Langlands.LatticeModifications.Tree.Edge
