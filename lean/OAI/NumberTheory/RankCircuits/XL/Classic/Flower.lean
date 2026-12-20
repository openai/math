module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Bud
import OAI.NumberTheory.RankCircuits.XL.Classic.Score
import OAI.NumberTheory.RankCircuits.XL.Classic.Notes

/-! Bud lemmas. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

open Filter North UpperHalfPlane CongruenceSubgroup
variable {p : Nat.Primes} {M N r : ℕ} {t : Nat.Primes → ℤ_[p]}

theorem Step.level (hs : Step p N r t) (d : N ∣ M) : Step p M r t := by
  obtain ⟨f, hf⟩ := hs
  have hΓ : (Gamma0 M : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)) ≤ Gamma0 N :=
    Subgroup.map_mono (OAI.NumberTheory.Transcendence.MixedTate.Modular.gamma0_le d)
  exact ⟨{ toFun := f
           slash_action_eq' := fun γ h => f.slash_action_eq' γ (hΓ h)
           holo' := f.holo'
           bdd_at_cusps' := fun h => f.bdd_at_cusps' (h.mono hΓ) }, hf⟩

theorem Bud.level (h : Bud p N t) {k : ℕ} (d : N ∣ M * p.val^k) : Bud p M t := by
  intro r
  obtain ⟨e,h⟩ := h r
  refine ⟨k + e, h.level ?_⟩
  rw [pow_add, ← mul_assoc]
  exact mul_dvd_mul_right d _

theorem Bud.step (h : Bud p N t) (r k : ℕ) :
    ∃ e, k ≤ e ∧ Step p (N * p.val^e) r t := by
  obtain ⟨e,h⟩ := h r
  refine ⟨e+k, Nat.le_add_left .., h.level ?_⟩
  rw [pow_add, ← mul_assoc]
  exact dvd_mul_right ..

theorem Atlas.StrongAt.step {A : Atlas} (h : A.StrongAt N)
    (ht : ∀ᶠ q in cofinite, t q = A.trace q) (r : ℕ) :
    Step p N r t := by
  obtain ⟨f,hs,_⟩ := h.cusp
  let g : ModularForm (Gamma0 N) 2 := f
  let : NeZero N := ⟨h.pos.ne'⟩
  obtain ⟨u, hu, _⟩ := Tone.ofForm
    ((OAI.NumberTheory.Transcendence.MixedTate.Modular.gamma_le_gamma1 N).trans (Gamma1_in_Gamma0 N)) g
  have hn (n : ℕ) : heard p g n = A.coeff n := by
    have hs' : Score u.val _ := hu.symm ▸ hs
    rw [heard, ← hu, congrFun (Tone.unique_notes hs') n, map_intCast]
  have hp : 0 ≤ (p : ℝ)⁻¹ ^ r := pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _
  refine ⟨g, ?_, ?_⟩
  · rw [hn, coeff_one, Int.cast_one, sub_self, norm_zero]; exact hp
  obtain ⟨B, hb⟩ := large_iff.mp (A.often.and ht)
  refine ⟨B, fun q hq n _ _ => ?_⟩
  suffices heard p g (q.val*n) + (if q.val ∣ n then (q : QL p) * heard p g (n/q.val) else 0)
      = t q • heard p g n by rw [this, sub_self, norm_zero]; exact hp
  obtain ⟨hg,he⟩ := hb q hq
  rw [he, Algebra.smul_def, map_intCast, hn, hn, hn, coeff_rec, det, ite_eq_left hg]
  split <;> push_cast <;> ring

theorem Atlas.StrongAt.bud {A : Atlas} (h : A.StrongAt N)
    (ht : ∀ᶠ q in cofinite, t q = A.trace q) :
    Bud p N t :=
  fun r => ⟨0, by simpa using h.step ht r⟩

end OAI.NumberTheory.RankCircuits.XL.Classic
