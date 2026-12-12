module

public import OAI.NumberTheory.Transcendence.Schanuel.ThermalSystem.Basic

/-!
# Reference states and the ideal approximation condition
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Swap
open CAT
open scoped unitInterval

open Circuit Presentation Filter
open scoped Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι}

/-- MatrixIso approximates a swap-like permutation exponentially well.
Only the recovery of the second coordinate from the first input
and first output is required: if the first input is the lamp, this
ensures it gets displaced. -/
def Ideal (M X : ThermalReg w) (g : M ◇ X ◇ X ⇝ M ◇ X ◇ X) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in w.U,
    ∃ p : Equiv.Perm (X i × X i),
      Function.Bijective (fun z => (z.1, (p z).1)) ∧
      ‖g.mat i - ((1 : Matrix (M i) (M i) ℂ) ⊗ₖ p.pmat ℂ)‖ ≤ Real.exp (-c / w.temp i)

/-- Lamp at temperature `s`, used in global `Lamp` declarations. -/
def bulb (E : ThermalSystem w) (X H L : ThermalReg w) (e : ∀ i, (H i × L i) ≃ X i) (s : ℝ) : E X :=
  run (MatrixIso.perm e) (E.ghz H 0 s ⊠ E.cold L)

variable (E : ThermalSystem w) (X H L : ThermalReg w) (e : ∀ i, (H i × L i) ≃ X i)

lemma bulb_zero : bulb E X H L e 0 = E.cold X := by
  rw [bulb, E.ghz_zero, E.pack_cold, E.run_cold]

lemma dist_bulb (h : H.Warm) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (bulb E X H L e s) (bulb E X H L e t) = Real.sqrt (H.rate / 2) * |s-t| := by
  refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
  rw [bulb, bulb, dist_run, dist_pack_right, E.dist_ghz_sq h hs ht,
    mul_pow, Real.sq_sqrt (by have := h.nonneg; positivity), sq_abs]
  simp

lemma dist_cold_bulb (h : H.Warm) {s : ℝ} (hs : 0 ≤ s) :
    dist (E.cold X) (bulb E X H L e s) = Real.sqrt (H.rate / 2) * s := by
  rw [← bulb_zero E X H L e, dist_bulb E X H L e h le_rfl hs, zero_sub, abs_neg,
    abs_of_nonneg hs]

lemma chord_bulb (h : H.Warm) {s : ℝ} (hs : 0 ≤ s) (t : I) :
    chord (E.cold X) (bulb E X H L e s) t = bulb E X H L e (t * s) := by
  have ht := mul_nonneg t.2.1 hs
  symm
  apply eq_chord
  · rw [dist_comm, dist_cold_bulb E X H L e h ht, dist_cold_bulb E X H L e h hs]
    exact le_of_eq (by ring)
  · rw [dist_comm, dist_bulb E X H L e h hs ht,
      abs_of_nonneg (sub_nonneg.mpr <| mul_le_of_le_one_left hs t.2.2),
      dist_cold_bulb E X H L e h hs]
    exact le_of_eq (by ring)

end OAI.NumberTheory.Transcendence.Schanuel.Swap
