module

public import OAI.NumberTheory.Langlands.LatticeModifications.SpeedFocus

/-!
# Rank units

Manuscript 4, `force:units` and `rates:resolutions`.
-/

@[expose] public section

noncomputable section

open Real

namespace OAI.NumberTheory.Langlands.LatticeModifications

/-- Numerical parameters needed for rank bookkeeping. -/
structure Gears where
  /-- Real dimension -/
  g : ℕ
  /-- Haar density constant -/
  haar : ℝ
  haar_pos : 0 < haar
  /-- Speed λ of a smooth thermal -/
  lam : Micro → ℝ
  lam_pos : ∀ m, 0 < lam m
  lam_bdd : ∃ c, 0 < c ∧ ∀ m, lam m ∈ Set.Icc c c⁻¹

namespace Gears

positivity_by Gears.haar _ using haar_pos
positivity_by Gears.lam _ _ using lam_pos

variable (q : Gears) (x : Chip) (m : Micro)

/-- Offset measure μ_i. We use the leading term rather than
the exact Haar measure of the offset cube. -/
def mu : ℝ := q.haar * x.side m ^ q.g

/-- The a_i of (`rates:density`), using the actual displayed rate. -/
def scan : ℝ := x.amp m * √(m.wt (x.smoothW m)) * q.lam m

/-- Sampling density D_i^∞. -/
def density : ℝ := q.haar⁻¹ * (m.M * m.gain * q.scan x m / √(2 * π)) ^ q.g

/-- Price e_i from (`force:dA`). -/
def cost : ℝ := m.mass * q.density x m * q.mu x m

lemma mu_pos : 0 < mu q x m := by unfold mu; positivity

positivity_by mu _ _ _ using mu_pos

lemma scan_pos : 0 < scan q x m := by unfold scan; positivity

positivity_by scan _ _ _ using scan_pos

lemma density_pos : 0 < density q x m := by unfold density; positivity

positivity_by density _ _ _ using density_pos

lemma cost_pos : 0 < cost q x m := by unfold cost; positivity

positivity_by cost _ _ _ using cost_pos

/-- Prefactor in d_A, given ratio v / ∏ b^{d_h}. -/
def boost (d : ℕ) (ratio : ℝ) (x : Chip) (m : Micro) : ℝ :=
  ratio * ((x.speed m) ^ d / q.mu x m)

lemma boost_pos (d : ℕ) {ratio : ℝ} (h : 0 < ratio) : 0 < q.boost d ratio x m := by
  unfold boost; positivity

variable {T : Type*}

/-- Rank unit d_A for a word A (one slot).
For the empty word use 1. For ties in speed (before microscopic regime),
we take maximum boost among the maximizers. -/
def unit (d : ℕ) (A : Finset T) (ratio : T → ℝ)
    (chip : T → Chip) (micro : T → Micro) : ℝ :=
  if h : A.Nonempty then
    (ofLex (A.sup' h fun t => toLex ((chip t).speed (micro t),
      q.boost d (ratio t) (chip t) (micro t)))).2 *
      ∏ t ∈ A, q.cost (chip t) (micro t)
  else 1

@[simp]
lemma unit_empty (d : ℕ) (ratio : T → ℝ) (chip : T → Chip) (micro : T → Micro) :
    q.unit d ∅ ratio chip micro = 1 := by simp [unit]

variable (d : ℕ) {A : Finset T} (ratio : T → ℝ) (chip : T → Chip) (micro : T → Micro)

lemma exists_unit_eq (h : A.Nonempty) :
    ∃ f ∈ A, (∀ t ∈ A, (chip t).speed (micro t) ≤ (chip f).speed (micro f)) ∧
      q.unit d A ratio chip micro =
        q.boost d (ratio f) (chip f) (micro f) * ∏ t ∈ A, q.cost (chip t) (micro t) := by
  let w := fun t => toLex ((chip t).speed (micro t), q.boost d (ratio t) (chip t) (micro t))
  obtain ⟨f, hf, e⟩ := A.exists_mem_eq_sup' h w
  refine ⟨f, hf, fun t ht => Prod.Lex.monotone_fst (w t) (w f) ?_, ?_⟩
  · rw [← e]
    exact Finset.le_sup' w ht
  · rw [unit, dite_eq_left h, e]
    rfl

lemma unit_eq {f : T} (hf : f ∈ A)
    (h : ∀ t ∈ A, t ≠ f → (chip t).speed (micro t) < (chip f).speed (micro f)) :
    q.unit d A ratio chip micro =
      q.boost d (ratio f) (chip f) (micro f) * ∏ t ∈ A, q.cost (chip t) (micro t) := by
  obtain ⟨t, ht, ht', e⟩ := q.exists_unit_eq d ratio chip micro ⟨f, hf⟩
  obtain rfl : t = f := by_contra fun hn => (h t ht hn).not_ge (ht' f hf)
  exact e

lemma unit_pos (h : ∀ t ∈ A, 0 < ratio t) :
    0 < q.unit d A ratio chip micro := by
  rcases A.eq_empty_or_nonempty with he | hn
  · rw [he, unit_empty]
    exact one_pos
  obtain ⟨t, ht, _, e⟩ := q.exists_unit_eq d ratio chip micro hn
  rw [e]
  exact mul_pos (q.boost_pos _ _ _ (h t ht)) (Finset.prod_pos fun _ _ => q.cost_pos ..)

end Gears

end OAI.NumberTheory.Langlands.LatticeModifications
