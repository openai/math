module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Grip
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Palette

/-! Auxiliary dial range for the instrument. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open ClockData

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
variable {i : S.clock.Aux} {t : S.clock.Color}

private lemma mid (h : S.clock.Basic t) (b : Bool) :
    S.clock.extraTime t (.inr i) b ∈
      Set.Icc (t (S.clock.onset (.inr i))) (t ⟨.inr i,(1 : Fin 2)⟩) := by
  have hs : 0 < S.clock.slack t (S.clock.onset (.inr i)) := h.aux_slack_pos ..
  obtain ⟨h₁,h₂,h₃,_⟩ := extraTime_chain hs
  cases b
  · exact ⟨h₁.le,(h₂.trans h₃).le⟩
  · exact ⟨(h₁.trans h₂).le,h₃.le⟩

private lemma hours (h : S.clock.Basic t) (w : S.clock.Variant) :
    (S.dial t w).extra (.inr i) ∈ Set.Icc
      (S.clock.variantColor t w (S.clock.onset (.inr i)))
      (S.clock.variantColor t w ⟨.inr i,(1 : Fin 2)⟩) := by
  have left := Set.left_mem_Icc.mpr
    ((h.variantColor w).mono (.inr i) (show (0 : Fin 2) < 1 by decide)).le
  rcases w with _ | (_|⟨a,b⟩)
  · exact left
  · exact left
  · simp only [dial, variantScalar]
    split
    · subst a
      exact mid h b
    · exact left

lemma AuxSpans.plays (hs : S.AuxSpans p t i) (h : S.clock.Basic t) (w : S.clock.Variant) :
    Dial.Plays p (S.dial t w) i := by
  have e : (S.dial t w).color = S.clock.variantColor t w := by
    simp only [dial]
    split <;> rfl
  constructor
  · rw [Dial.a₁, e]
    exact (hs w (0 : Fin 2)).1
  · rw [Dial.a₁, e]
    exact (hours h w).1
  · rw [Dial.a₂, e]
    exact (hours h w).2
  · rw [Dial.a₂, e]
    exact (hs w (1 : Fin 2)).2

theorem InstrumentLaw.sounds [HaveKinematics] : S.InstrumentLaw where
  step _ _ B _ := step_instrument B
  reads B _ w j x hi tag h hs := (hs.plays h w).grip B j x hi tag

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
