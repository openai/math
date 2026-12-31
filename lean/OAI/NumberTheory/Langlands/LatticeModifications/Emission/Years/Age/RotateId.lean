module

public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Welcome
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Raise
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Chrono

/-! # Constant walk -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age

open Lab DG Supply _root_.CategoryTheory

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
variable {x : Years K T} {U : UFrame I} {p : x.Buttons} {s : ℕ → ℕ}
variable {d : Deck U} {m : T.Records} {F : Face}
variable [DayLaw] [BookLaw] [SealLaw]

theorem next_stationary (h : x.Age U p s d F m) (c) :
    x.next U c F m F m = 𝟙 _ := by
  have e : Theme.Records.Augment U F m F m 1 := .self m le_rfl rfl
  have a := (h.sale c h e).admit
  have i := h.incl_iso c h e le_rfl
    ⟨_,h.decks.valid.last_mem h.decks.nonempty, fun _ k => (h.decks.valid.le_last k).1⟩
  rw [← cancel_epi (x.next U c F m F m),Category.comp_id]
  exact a.comp a a.admits

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age
