module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Scope
import Mathlib.Tactic.Ring

/-!
# Lens packets and the sample pulse
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace

open Surface

variable {K : Sky} {S : Static} {F : Surface K S}
variable {A : Alphabet} {P : F.Plan A} {δ : ℝ}

variable {κ : Type} [Fintype κ] {X : Shape K} {D : κ → Shot} {B : Alphabet}

def lensScope (P : F.Plan A) (X : Shape K) (D : κ → Shot) : Scope κ P (F.slot X) where
  T i a := {
    e := fun j => F.lens (D j) (P.cell i a) X
    weight := fun j => (D j).area (P.cell i a) X / (P.c * X.mass)
  }

namespace Lens

theorem obj (f : Port A B) (Z : (F.slot X).Flag B) :
    (lensScope P X D).obj f Z = P.lensPair X D f Z := rfl

private theorem norm {v g k b : ℝ} (hv : 0 < v) (h : |g - v * k| ≤ b * v) :
    |g/v - k| ≤ b := by
  rw [div_sub' hv.ne', abs_div, abs_of_pos hv]
  exact (div_le_iff₀ hv).mpr h

private theorem factor (hp : P.Valid δ) (i) :
    P.c * X.mass * fraction P i = P.m i * X.mass := by
  unfold fraction
  rw [mul_right_comm, mul_div_cancel₀ _ hp.mass_pos.ne']

private theorem expect_div {I : Type} (p : FinLaw I) (f : I → ℝ) (c : ℝ) :
    p.expect (fun i => f i / c) = p.expect f / c := by
  simp only [div_eq_mul_inv, p.expect_mul_const]

theorem good (hp : P.Valid δ) (hx : P.Target δ X D)
    (ha : ∀ i a j, 0 ≤ (D j).area (P.cell i a) X) :
    (lensScope P X D).Good δ := by
  have hv := mul_pos hp.mass_pos hx.pos
  constructor
  · intro i a
    refine ⟨fun j => div_nonneg (ha i a j) hv.le, fun x => ?_⟩
    simp only [lensScope, Packet.left, div_mul_eq_mul_div, ← Finset.sum_div]
    apply norm hv
    rw [← mul_assoc, factor hp, mul_assoc (δ ^ 4), mul_comm (fraction P i), factor hp,
      ← mul_assoc (δ ^ 4)]
    exact hx.left i a x
  · intro _ z
    simp only [Scope.right, lensScope, Packet.right, div_mul_eq_mul_div,
      ← Finset.sum_div, expect_div]
    apply norm hv
    rw [← mul_assoc (δ ^ 4)]
    exact hx.right z

theorem meter (σ : Sampler P δ) (w : σ.Sample) (f : Port A B)
    {L : Shape K} (m : L.Partition fun i => P.cell i (w i).1)
    (x : (F.slot L).Cut B)
    (hx : ∀ i, (F.proj m i).cut x =
      (F.slot (P.cell i (w i).1)).push f (σ.cut i (w i).1 (w i).2))
    (Z : (F.slot X).Flag B) :
    ((lensScope P X D).meter σ).sum w f Z = F.pulse D m x Z / (P.c * X.mass) := by
  unfold Surface.pulse
  simp_rw [hx, Finset.sum_div, ← div_mul_eq_mul_div]
  rfl

end Lens
end OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace
