module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Cells

/-!
# Charge certificate

The arena proof runs in two stages: producing this finite certificate by
charging ranks on the raw objects; and reading it at calibrated weights.

Here X, Y, Z record, per split, the increments of saved rank charged on
the fast, slow, and whole sides; on the whole side we also have J, a joint
charge across all the splits. All are limiting label-means. X, Z and J are
scaled down by σ, the product of poly(G) over slots, so that X ≤ 1 and
the joint profile is dominated by the product cell distribution.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer
open scoped Classical

def factor (d k : ℕ) (G : ℝ) := levy d G ^ k * poly d G ^ k

variable {n S α : Type} [Fintype n] [Fintype S] [Fintype α]

def Cells.Pays (c : Cells S α) (d : ℕ) (y : ℝ) (Y : α → ℝ) :=
  ∃ t r : Tune S, t.fully ∧ t.volume = 1 ∧ r.below t ∧ r.volume = 1 - y ∧
    ∀ a, (∀ k, 0 < c.s a k) →
      r.raise (c.before a) (c.s a) ≤ weight d (c.s a) * Y a

structure Credit (c : Cells S α) (d : ℕ) (G R : ℝ) (x y : n → ℝ) (z : ℝ) where
  X : n → ℝ
  Y : n → α → ℝ
  Z : n → α → ℝ
  J : (n → α) → ℝ
  Xcap (j) : X j ∈ Set.Icc 0 1
  Ycap (j a) : Y j a ∈ Set.Icc 0 (c.mass d a)
  Jcap (a) : J a ∈ Set.Icc 0 (∏ j, c.mass d (a j))
  fast (j) : 1 - x j ≤ factor d (Fintype.card S) G * X j
  whole : factor d (Fintype.card S) G * (∑ a, J a) ≤ R * (1 - z)
  slow (j) : c.Pays d (y j) (Y j)
  spill (j a) : Y j a + c.mass d a * (X j - 1) ≤ Z j a
  total (j) : ∑ a, Z j a = ∑ a, J a
  weighted (j) : ∑ a, c.w a * Z j a ≤ ∑ a, c.w (a j) * J a

end OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer
