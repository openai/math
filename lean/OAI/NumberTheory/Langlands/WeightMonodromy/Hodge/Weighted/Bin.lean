module

public import Mathlib.NumberTheory.NumberField.House

/-!
# Archimedean bins

For every conjugate, both components. With independently variable radii.
We do not optimize the power in the counting bound.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

open NumberField

variable {E : Type} [Field E] [NumberField E]

namespace Bin

/-- Number of intervals per coordinate. -/
def n (u : ℝ) := ⌈4 * u⌉₊ + 1

lemma n_pos (u : ℝ) : 0 < n u := Nat.succ_pos _

lemma n_le {u} (hu : 1 ≤ u) : n u ≤ (6 * u : ℝ) := by
  rw [n, Nat.cast_add, Nat.cast_one]
  linarith [Nat.ceil_lt_add_one (show 0 ≤ 4 * u by linarith)]

/-- Points in complex disk of radius `r*u` get bins from n²,
with collisions only up to distance r. -/
def pos (r u x : ℝ) := 2 * (x / r + u)

def digit (r u x : ℝ) : Fin (n u) :=
  ⟨⌊pos r u x⌋₊ % n u, Nat.mod_lt _ (n_pos u)⟩

variable {r u : ℝ}

private lemma digit_spec {x : ℝ} (hr : 0 < r) (hx : |x| ≤ r * u) :
    pos r u x ∈ Set.Ico ((digit r u x).val : ℝ) ((digit r u x).val + (1 : ℝ)) := by
  have hx' : |x/r| ≤ u := by
    rwa [abs_div, abs_of_pos hr, div_le_iff₀' hr]
  have h0 : 0 ≤ pos r u x := by unfold pos; linarith [(abs_le.mp hx').1]
  have hf := Nat.floor_le h0
  have h1 : (⌊pos r u x⌋₊ : ℝ) ≤ (⌈4*u⌉₊ : ℝ) :=
    hf.trans (le_trans (by unfold pos; linarith [(abs_le.mp hx').2]) (Nat.le_ceil (4*u)))
  have h2 : ⌊pos r u x⌋₊ < n u := Nat.lt_succ_of_le (by exact_mod_cast h1)
  rw [show (digit r u x).val = ⌊pos r u x⌋₊ from Nat.mod_eq_of_lt h2]
  exact ⟨hf,Nat.lt_floor_add_one _⟩

private lemma digit_close {x y : ℝ} (hr : 0 < r)
    (hx : |x| ≤ r * u) (hy : |y| ≤ r * u) (h : digit r u x = digit r u y) :
    |x - y| ≤ r / 2 := by
  have h1 := digit_spec hr hx
  have h2 := digit_spec hr hy
  rw [h] at h1
  have hh : |x / r - y / r| ≤ 1 / 2 := by
    unfold pos at *
    rw [abs_le]
    constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]
  rw [← sub_div, abs_div, abs_of_pos hr, div_le_iff₀' hr, mul_one_div] at hh
  exact hh

variable (u : (E →+* ℂ) → ℝ)

abbrev Codes := (σ : E →+* ℂ) → Fin (n (u σ)) × Fin (n (u σ))

/-- Archimedean bins. -/
def id (r : ℝ) (x : E) : Codes u :=
  fun σ => (digit r (u σ) (σ x).re, digit r (u σ) (σ x).im)

variable {u}

lemma close {x y : E} (hr : 0 < r)
    (hx : ∀ σ, ‖σ x‖ ≤ r * u σ) (hy : ∀ σ, ‖σ y‖ ≤ r * u σ)
    (h : id u r x = id u r y) :
    house (x-y) ≤ r := by
  rw [house, pi_norm_le_iff_of_nonneg hr.le]
  intro σ
  change ‖σ (x-y)‖ ≤ r
  rw [map_sub]
  have e := congrFun h σ
  have he := congrArg Prod.fst e
  have hi := congrArg Prod.snd e
  have hr' := digit_close hr ((Complex.abs_re_le_norm _).trans (hx σ))
    ((Complex.abs_re_le_norm _).trans (hy σ)) he
  have hi' := digit_close hr ((Complex.abs_im_le_norm _).trans (hx σ))
    ((Complex.abs_im_le_norm _).trans (hy σ)) hi
  exact (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add hr' hi').trans_eq (add_halves r))

lemma card (hu : ∀ σ, 1 ≤ u σ) :
    (Nat.card (Codes u) : ℝ) ≤ (∏ σ, 6 * u σ) ^ 2 := by
  classical
  unfold Codes
  rw [Nat.card_eq_fintype_card, Fintype.card_pi]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_prod, Nat.cast_mul, ← Finset.prod_pow]
  apply Finset.prod_le_prod₀
  · intros; positivity
  · intro σ _
    have : 0 ≤ u σ := zero_le_one.trans (hu σ)
    rw [sq]
    gcongr <;> exact n_le (hu σ)

end Bin
end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
