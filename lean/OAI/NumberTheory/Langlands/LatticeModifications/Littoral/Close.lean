module

public import OAI.NumberTheory.Langlands.LatticeModifications.Littoral.Axle
import OAI.NumberTheory.Langlands.LatticeModifications.Littoral.Sand
import OAI.NumberTheory.Langlands.LatticeModifications.Littoral.Diode
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore

/-!
# Broad tester readings

The annual envelope widths in a Wide sheet squeeze selected words.
Thus Glint implies Coast and we can use the littoral bare payroll.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Littoral

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

open FullTest

private theorem coast {s : Station I} {m} {p : Sheet M.N Idle}
    (d : s.Adjusted) (h : Glint s m p) : Coast s m p where
  aligned := h.term.mono fun _ t j => (t j).1
  white := h.white
  book := h.term.mono fun _ t j => h.white.nonneg.trans (t j).2.1
  mass := h.mass
  wears A a := by
    have sub : ∀ᶠ i in s.U.f, A i ⊆ p.box.use i := by
      filter_upwards [a] with i w
      obtain ⟨j,e⟩ := w
      rw [← e]
      exact p.box.subset_use i j
    have op := h.regular.mono sub
    have sand : ∀ᶠ i in s.U.f, p.tag.width ≤ (A i).width ∧ (A i).width ≤ p.tag.year i := by
      filter_upwards [h.term,a] with i t w
      obtain ⟨j,e⟩ := w
      rw [← e]
      exact (t j).2
    have n := Near.from_approach h.approaches d.pad
    refine ⟨⟨⟨n.supports, ?_, sand.mono (fun _ h => h.1), ?_⟩,
      h.allowed.mono sub, ?_, d.trim _ op.spare⟩, op⟩
    · filter_upwards [sand,n.current] with i b f c k
      exact le_antisymm ((b.2 c).trans (f c k).le) ((n.supports c k).ge.trans (b.1 c))
    · intro c e z
      filter_upwards [sand,n.upper c e z] with _ b v
      exact (b.2 c).trans v
    · filter_upwards [h.badge,a] with i t w
      obtain ⟨j,e⟩ := w
      rw [← e]
      exact ⟨t.1 j,t.2⟩

private theorem axleProof : Axle where
  seen u h := (coast u.key.aboard.toAdjusted h).seen u.dock
  dust u h := (coast u.key.aboard.toAdjusted h).dust u.dock
  cast u h g := Flotilla.read u ⟨h.sound,h.motion⟩ fun _ =>
    coast u.key.aboard.toAdjusted (g _)

theorem axle : Axle := by
  exact axleProof

theorem diodeProof : Diode := by
  exact diode

end OAI.NumberTheory.Langlands.LatticeModifications.Littoral
