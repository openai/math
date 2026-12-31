module

public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.ThreadPolicy
public import OAI.NumberTheory.Langlands.LatticeModifications.Touchdown.Epoch
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Deck.DeckStock
import OAI.NumberTheory.Langlands.LatticeModifications.Calendar.Kindle

/-!
Sleeve patch authority

If the deck runs entirely on tempo t and has a lit lane,
then the Sleeve policy supports both seed and tester regrowth.
More generally require one lit lane cofinal with that tempo.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

open Supply Filter
open scoped Topology

open Touchdown Calendar

variable {I : Type} {U : UFrame I} {F : Face} {d : Deck U} {c : Card U}

theorem leading {x : Roster I} (h : x.Decks d F) (k : c ∈ d)
    (g : d.last.tempo ≤ c.tempo) :
    Leading U x.kit F c.lane := by
  have a := h.valid.leading h.covers k g
  exact ⟨a.1,(h.kit.and a.2).mono fun _ p => p.1.symm ▸ p.2⟩

open Emission FullTest
variable {T : Theme I} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]

theorem touch_late (P : Bonus.Port K T) {p s d}
    (a : P.x.Age P.U p s d P.F P.m)
    {c : Card P.U} (k : c ∈ d) (g : d.last.tempo ≤ c.tempo)
    {lit : ℕ → Bool} (l : lit c.name = true) :
    Nonempty (P.H.Patch fun x => tailor c.tempo lit x.w) ∧
      (stock P (tailor c.tempo lit)).Easy := by
  have h := leading a.decks k g
  constructor
  · exact ⟨{
      add := fun _ _ v w _ => v.union w
      inflate := a.decks.wellStocked.inflating
      ad := fun i => Saves (c.lane i)
      fill := replenish h a.scenery.rolesSeed.has
      const := fun _ r => .sleeve rfl l
        (budget_of_saves h.1 (lithe_card c) (r.mono fun _ z => z.1))
        (r.mono fun _ z => wick_saves z.1)
      slack := fun _ N t =>
        ⟨N,t,.of_forall (fun _ => le_rfl),fun _ _ r => .sleeve rfl l
          (budget_of_saves h.1 (lithe_card c) (r.mono fun _ z => z.1))
          (r.mono fun _ z => wick_saves z.1)⟩
    }⟩
  · exact {
      empty := tailor.empty ..
      mono := tailor.mono
      union := tailor.union
      starts := ⟨_, h,fun _ _ r _ _ v => tailor.sleeve rfl l
        ((budget_mini h.1 (lithe_card c) r).mono v) (v.mono fun _ e => wick_mini.mono e)⟩
    }

theorem touch_tailor (P : Bonus.Port K T) {p s d}
    (a : P.x.Age P.U p s d P.F P.m)
    {t : Tempo P.U} {lit : ℕ → Bool}
    (g : ∀ c ∈ d, c.tempo = t)
    (l : ∃ c ∈ d, lit c.name = true) :
    Nonempty (P.H.Patch fun x => tailor t lit x.w) ∧ (stock P (tailor t lit)).Easy := by
  obtain ⟨c,k,l⟩ := l
  rw [← g c k]
  exact touch_late P a k
    (by rw [g c k,g _ (a.decks.valid.last_mem a.decks.nonempty)]) l

end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve
