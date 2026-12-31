module

public import OAI.NumberTheory.Langlands.LatticeModifications.Touchdown.Plant
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Treaty
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Stage
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.TrayStock

/-!
# Trimming at a bare station

A bare Age provides patching and tester regrowth with absolute
width budget on the last lane.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Touchdown

open Supply Filter

variable {I : Type} {U : UFrame I} {F : Face}
variable {d : Deck U}

/-- Budget policy for the final lane **of the deck**. -/
abbrev Last (d : Deck U) := Budget U d.last.lane

theorem lithe_card (c : Card U) : Lithe U c.lane :=
  lithe_of_shape (F := c.shape) (.of_forall fun _ => rfl)

theorem last_leads {x : Roster I} (h : x.Decks d F) :
    Leading U x.kit F d.last.lane := by
  have h' := h.leading
  constructor
  · apply Tendsto.congr' _ h'.1
    filter_upwards [h.lane] with i e
    exact congrArg Lane.n e
  · filter_upwards [h'.2, h.lane] with i t e
    rwa [← e]

open Emission

variable {T : Theme I} {K : Ac.{0}} [Tensor K] {x : Years K T}
    {p : x.Buttons} {m : T.Records} {s : ℕ → ℕ} [Serre.Available.{0}]

theorem patch_epoch (a : x.Age U p s d F m) :
    Nonempty (((x.stage U).hedge m F).Patch fun x => Last d x.w) :=
  ⟨patch (last_leads a.decks) (lithe_card _)
    a.decks.wellStocked.inflating a.scenery.rolesSeed.has⟩

open FullTest

omit [Serre.Available] in
/-- Budget works in the tester, given a leading lithe lane. -/
theorem easy {M : PIT.Machine I} {S : Stock M} {l}
    (h : Leading S.U S.s.K S.F l) (e : Lithe S.U l)
    (policy : S.policy = Budget S.U l) :
    S.Easy where
  empty := by rw [policy]; exact Budget.empty _ _
  mono := by intro A B; rw [policy]; exact Budget.mono
  union := by intro A B; rw [policy]; exact Budget.union
  starts := by
    refine ⟨l,h,?_⟩
    intro b j d A _ k
    rw [policy]
    exact (budget_mini h.1 e d).mono k

/-- At any Age station, apply the last-lane budget policy to seeds and
to aggregate tester packet usages. -/
theorem touch (P : Bonus.Port K T) {p s d}
    (a : P.x.Age P.U p s d P.F P.m) :
    Nonempty (P.H.Patch fun x => Last d x.w) ∧ (stock P (Last d)).Easy :=
  ⟨patch_epoch a, easy (last_leads a.decks) (lithe_card _) rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Touchdown
