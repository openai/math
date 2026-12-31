module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Backbeat
public import OAI.NumberTheory.Langlands.PhaseGrid.Grid
import OAI.NumberTheory.Langlands.FinLaw.Entropy
import Mathlib.Data.Int.Interval

/-!
# Playback of digits via sensors

For d radix-b digits, encode messages as phases (rounding to grid Q).
The noisy phase reading on retrieval closely predicts another reading:
the d digits masked by the phase of the dry station letter (rounded
to grid b). Hence the sensor on this alphabet is close to heating
the masked digits.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Playback

open PhaseGrid ZMod GaloisReciprocity

/-- A block of digits of the hidden word. -/
abbrev block (d b : ℕ) [NeZero b] : Alphabet := .ofFinite (Fin d → Fin b)

theorem card_block (d b : ℕ) [NeZero b] : Nat.card (block d b) = b^d := by
  change Nat.card (Fin d → Fin b) = _
  simp [Nat.card_eq_fintype_card]

section

variable {d b Q : ℕ} [NeZero b] [NeZero Q]

def encode (Q : ℕ) [NeZero Q] (x : block d b) : Fin d → ZMod Q :=
  fun j => close Q (toAddCircle (finEquiv b (x j)))

def predict (b : ℕ) [NeZero b] (w : Fin d → ZMod Q) : block d b :=
  fun j => (finEquiv b).symm (close b (toAddCircle (w j)))

def scramble (b : ℕ) [NeZero b] (w : Fin d → ZMod Q) : Equiv.Perm (block d b) :=
  Equiv.addLeft (predict b w)

variable {L s : ℕ}

private theorem residual (z : ZMod Q) (x : ZMod b) (n : Fin L)
    (h : (L : ℝ) * b ≤ s * (Q : ℝ)) :
    let t := z + close Q (toAddCircle x) + n.val
    ‖toAddCircle (close b (toAddCircle z) + x - close b (toAddCircle t))‖ * b ≤ s + 2 := by
  have hp : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  have hq : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos _)
  intro t
  rw [map_sub, map_add, ← dist_eq_norm, ← le_div_iff₀ hp]
  let u := z + close Q (toAddCircle x)
  apply (dist_triangle4 _ (toAddCircle u) (toAddCircle t) _).trans
  have h₁ : dist (toAddCircle (close b (toAddCircle z)) + toAddCircle x)
      (toAddCircle u) ≤ 1 / b + 1 / (Q : ℝ) := by
    unfold u; rw [map_add]
    apply (dist_add_add_le ..).trans
    exact add_le_add (dist_close ..) ((dist_comm ..).le.trans (dist_close ..))
  have h₂ : dist (toAddCircle u) (toAddCircle t) ≤ (n.val : ℝ) / Q := by
    change dist _ (toAddCircle (u + _)) ≤ _
    rw [dist_comm, map_add, dist_self_add_left]
    exact noise_le _
  apply (add_le_add (add_le_add h₁ h₂) ((dist_comm ..).le.trans (dist_close ..))).trans
  have h₃ : (1 + (n.val : ℝ)) / Q ≤ s / (b : ℝ) :=
    (div_le_div_iff₀ hq hp).mpr
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast (show 1 + n.val ≤ L by omega)) hp.le).trans h)
  linear_combination h₃

private theorem small_entropy {Ω : Type} (p : FinLaw Ω) (y : Ω → block d b)
    (hy : ∀ ω j, ‖toAddCircle (finEquiv b (y ω j))‖ * b ≤ s + 2) :
    p.entropy y ≤ d * Real.log (2*s + 5) := by
  let S := Finset.Icc (-(s+2 : ℤ)) (s+2)
  let f (z : S) := (finEquiv b).symm (z.val : ZMod b)
  have hf (ω j) : ∃ z : S, y ω j = f z := by
    obtain ⟨z, he, hz⟩ := circle_lift (finEquiv b (y ω j))
    have h : |z| ≤ s + 2 := by exact_mod_cast (hz.le.trans (hy ω j))
    exact ⟨⟨z, Finset.mem_Icc.mpr (abs_le.mp h)⟩,
      ((finEquiv b).injective (by simp [f, he]))⟩
  choose z he using hf
  rw [show y = (fun ω j => f (z ω j)) by funext ω j; apply he]
  apply (p.entropy_comp_le z (fun w j => f (w j))).trans
  apply (p.entropy_le_log_card z).trans_eq
  have hc : S.card = 2*s + 5 := by rw [Int.card_Icc]; omega
  simp [Nat.card_eq_fintype_card, hc, Real.log_pow]

end


theorem replay [EN.PredictionResults] {G I : Type}
    (R : Recipe G I) (i : I) {S : Static} {C : Climate S} (hc : C.Valid)
    (hd : R.L i ∣ R.Q) (ht : 0 ≤ R.theta) {b s : ℕ} [NeZero b]
    (noise : (R.L i : ℝ) * b ≤ s * (R.Q : ℝ))
    (cost : R.quota i ≤ sizeAt R.theta (block (R.d i) b)) :
    dist (S.run (R.pickup i (block (R.d i) b) (encode R.Q)) (R.ringlet C i))
      (C.tag (R.mask i (scramble b)) R.theta) ^ 2 ≤
      4 * R.theta^2 * (R.d i * Real.log (2*s + 5)) := by
  apply (R.pickup_recover i hc hd ht _ _ (R.mask_noise i (scramble b)) (predict b)).trans
  apply (add_le_of_nonpos_left (sub_nonpos.mpr cost)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply small_entropy
  rintro ⟨x, z, n⟩ j
  let t := z + encode R.Q x + R.embedNoise i n
  change ‖toAddCircle (finEquiv b (predict b z j + x j - predict b t j))‖ * b ≤ _
  rw [map_sub, map_add]
  simp only [predict, RingEquiv.apply_symm_apply]
  exact residual (z j) _ (n j) noise

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Playback
