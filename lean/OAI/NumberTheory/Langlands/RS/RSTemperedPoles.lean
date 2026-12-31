module

public import OAI.NumberTheory.Langlands.StrongAPI
import OAI.NumberTheory.Langlands.UCusp.Operations

/-!
# Pole theorem for tempered pairs

Combined with `StrongFE`, yields `Theorem` assuming general temperedness.
-/

public section

namespace OAI.NumberTheory.Langlands.RS

class TemperedPoles (F : Type) [Field F] [NumberField F] : Prop where
  poles {n m : ℕ} [NeZero n] [NeZero m] (π : UCusp F n) (τ : UCusp F m)
    (hπ : π.loc.Tempered) (hτ : τ.loc.Tempered) :
    PoleLaw π τ

open Complex

variable {F : Type} [Field F] [NumberField F] {n : ℕ} {π τ : UCusp F n}

lemma PoleLaw.at_one (h : PoleLaw π τ) (hp : (π.pair τ).completedCentered.ord 1 < 0) :
    π = τ.dual := by
  obtain ⟨c,hc⟩ : ∃ c, Exceptional π τ c :=
    by_contra fun hn => hp.not_ge (h.regular hn _)
  have he := h.exceptional c hc 1
  dsimp only at he
  split_ifs at he with hx
  · have : c = 0 := by
      rcases hx with hx|hx <;> simpa using (congrArg im hx.symm)
    subst c
    obtain ⟨_, hc⟩ := hc
    simpa [UCusp.shift_zero] using hc
  · exact False.elim (hp.not_ge he)

end OAI.NumberTheory.Langlands.RS
