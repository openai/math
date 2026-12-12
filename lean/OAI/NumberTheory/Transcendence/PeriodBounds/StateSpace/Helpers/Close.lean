module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Base

/-!
# Basic localization
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Filter

variable [Digit] {A : Arena} {t : Therm} {ι : Type} [Finite ι]
variable {a b : Bond} {S : ℝ}

namespace AmbientSpace
variable {x : AmbientSpace A t ι}

lemma Close.mono (h : x.Close a S) (g : a ≤ b) : x.Close b S := by
  intro n hn
  obtain ⟨y,k,d⟩ := h n (hn.faster g.1)
  exact ⟨y,k,d.trans (g.2 n)⟩

lemma Close.localized (h : x.Close a S) : x.Localized := by
  obtain ⟨d,k⟩ := (a.ready_eventually S).exists
  exact ⟨{ a with delay := d }, fun _ hn => h _ (k.later hn.waited)⟩

lemma Localized.mem (h : x.Localized) : x ∈ StateSpace.carrier A t ι :=
  StateSpace.padSet_subset (subset_closure h)

lemma Close.mem (h : x.Close a S) : x ∈ StateSpace.carrier A t ι := h.localized.mem

end AmbientSpace

namespace StateSpace
variable {x : StateSpace A t ι}

lemma Close.mono (h : x.Close a S) (g : a ≤ b) : x.Close b S :=
  AmbientSpace.Close.mono h g

lemma Close.localized (h : x.Close a S) : x.Localized :=
  AmbientSpace.Close.localized h

lemma Localized.eventually (h : x.Localized) : ∀ᶠ a : Bond in atTop, x.Close a 1 :=
  let ⟨a,g⟩ := h
  (eventually_ge_atTop a).mono fun _ => g.mono

end StateSpace
end OAI.NumberTheory.Transcendence.PeriodBounds
