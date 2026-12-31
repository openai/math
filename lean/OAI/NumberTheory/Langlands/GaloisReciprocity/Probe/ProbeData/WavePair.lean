module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Wave
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Initial
import OAI.NumberTheory.Langlands.FRep.SimpleBase

/-!
# Pairings and normalization of wire coefficients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData

open scoped ComplexConjugate

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}
  {S : OpenSubgroup (AbsGal ℚ)} {d : ProbeData ι S}

lemma Basic.size_pos (h : d.Basic) (i) : 0 < d.size i := (h.simple i).dim_pos

lemma Basic.size_ne (h : d.Basic) (i) : (d.size i : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (h.size_pos i).ne'

private lemma pair_aux (n : ℕ) (z w t : ℂ) :
    conj (z / Real.sqrt 2 / Real.sqrt n) * (w / Real.sqrt 2 / Real.sqrt n) * t =
      conj z * w * (t / n) / 2 := by
  rw [map_div₀, map_div₀, Complex.conj_ofReal, Complex.conj_ofReal]
  rw [div_mul_div_comm, div_mul_div_comm, ← sq, ← sq]
  simp only [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Complex.ofReal_ofNat, Complex.ofReal_natCast]
  ring

private lemma wave_pair (d : ProbeData ι S) (p q : Bool) (g g' : S) (t : d.I ⊕ d.J → ℂ) :
    ∑ i, conj (d.wave p g i) * d.wave q g' i * t i =
      (∑ i, conj (d.x g i) * d.x g' i * (t (.inl i) / d.size (.inl i))) / 2 +
      (if p = q then (1:ℂ) else -1) *
      (∑ j, conj (d.y g j) * d.y g' j * (t (.inr j) / d.size (.inr j))) / 2 := by
  rw [Fintype.sum_sum_type]
  simp only [wave_inl, wave_inr, pair_aux, ← Finset.sum_div, Finset.mul_sum]
  cases p <;> cases q <;> simp

theorem Incidence.wave {g g' : S} {t : d.I ⊕ d.J → ℂ}
    (h : d.Incidence g g' t) (p : Bool) :
    ∑ i, conj (d.wave (!p) g i) * d.wave p g' i * t i = 0 := by
  unfold ProbeData.Incidence at h
  rw [wave_pair, ite_eq_right (by cases p <;> decide)]
  unfold size
  rw [h]
  ring

theorem Incidence.coeff {g g' : S} {t : d.I ⊕ d.J → ℂ}
    (h : d.Incidence g g' t) (p : Bool) :
    ∑ i, d.hotCoeff p g i * d.coldCoeff p g' i * t i = 0 := by
  calc
    _ = (d.hotScalar p g * d.coldScalar p g') *
      ∑ i, conj (d.wave (!p) g i) * d.wave p g' i * t i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [hotCoeff, coldCoeff]
        ring
    _ = 0 := by rw [h.wave p, mul_zero]

private lemma Basic.pair_x (h : d.Basic) (g : S) :
    ∑ i, conj (d.x g i) * d.x g i = 1 := by
  simp only [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum,
    h.unit_x, Complex.ofReal_one]

private lemma Basic.pair_y (h : d.Basic) (g : S) :
    ∑ j, conj (d.y g j) * d.y g j = 1 := by
  simp only [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum,
    h.unit_y, Complex.ofReal_one]

theorem Basic.incidence_self (h : d.Basic) (g : S) :
    d.Incidence g g (fun i => (d.size i : ℂ)) := by
  have hn : ∀ i, (d.size i : ℂ) / (d.V i).dim = 1 := fun i => div_self (h.size_ne _)
  simp only [ProbeData.Incidence, hn, mul_one, h.pair_x, h.pair_y]

theorem Basic.wave_pair_self (h : d.Basic) (p : Bool) (g : S) :
    ∑ i, conj (d.wave p g i) * d.wave p g i * d.size i = 1 := by
  rw [wave_pair, ite_eq_left rfl]
  simp only [div_self (h.size_ne _), mul_one, h.pair_x, h.pair_y]
  norm_num

theorem Basic.wave_unit (h : d.Basic) (p : Bool) (g : S) :
    ∑ i, ‖d.wave p g i‖ ^ 2 * d.size i = 1 := by
  have eq := h.wave_pair_self p g
  simp only [Complex.conj_mul'] at eq
  exact_mod_cast eq

theorem Basic.exists_wave_ne (h : d.Basic) (p : Bool) (g : S) :
    ∃ i, d.wave p g i ≠ 0 := by
  by_contra! hn
  have := h.wave_unit p g
  simp [hn] at this

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData
