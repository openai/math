module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clearance.Domain
public import OAI.NumberTheory.Langlands.LatticeModifications.CrownSunray

/-!
# A Loaded face supplies a bounded dial basis
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clearance

open Supply

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {q : l.Quake}
variable {σ : ℝ} {f : Face} {h : f → ℚ} {colors : f → S.clock.Color}

/-- Applies also to the schedule paint dial ('tint' particularized). -/
lemma Load.dial_basis (H : Load S.clock σ colors h) (w : q.SoundWave) (pos : 0 < σ)
    {d : f → Bool} :
    (q.dial w f (S.clock.tint d colors)).Basis (1 / σ / σ) := by
  apply q.dial_basis
  intro j
  obtain ⟨x, hx, hr, hb⟩ := H.lift j
  refine ⟨x, ?_, fun i => (le_div_iff₀' pos).mpr ((hb i).trans ?_)⟩
  · rw [ClockData.bleed_tint]
    ext k
    rcases eq_or_ne k j with rfl | n
    · rw [Pi.single_eq_same, hx]
    · rw [Pi.single_eq_of_ne n, hr k n]
  · refine le_trans ?_ ((le_div_iff₀' pos).mpr H.total)
    exact Finset.single_le_sum (fun a _ => pos.le.trans (H.base a)) (Finset.mem_univ i)

end OAI.NumberTheory.Langlands.LatticeModifications.Clearance
