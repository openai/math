module

public import OAI.NumberTheory.Langlands.LatticeModifications.Counter
public import OAI.NumberTheory.Langlands.LatticeModifications.DaisRim
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
import OAI.NumberTheory.Langlands.LatticeModifications.Day.Ambassador
import OAI.NumberTheory.Langlands.LatticeModifications.Day.Congress
import OAI.NumberTheory.Langlands.LatticeModifications.Day.BilletClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.SpireClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.GalaxyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Inspection
import OAI.NumberTheory.Langlands.LatticeModifications.Day.InspectorClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.CirroClosure

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Day

open _root_.Filter

variable [DayKit]

theorem fairway [Reamp.{0}] :
    ∀ᶠ t in daytime, Dais.Fairway t.W t.d t.r t.c := by
  filter_upwards [diplomatic, congress, reader, mast] with t a b c d
  exact ⟨a, b, c, d⟩

theorem revenue :
    ∀ᶠ t in daytime, Dais.Revenue t.W t.d t.r := by
  filter_upwards [glee] with t glee
  refine ⟨fun h => h.escrow, ?_⟩
  intro P g Q K f j v viable sub att gate pledge escrow
  obtain ⟨E, G, e, eq, gum⟩ := pledge
  exact glee.rise viable sub gate escrow G eq gum

theorem rim :
    ∀ᶠ t in daytime, Dais.Rim t.W t.d t.r t.c := by
  filter_upwards [revenue, sage, wake] with t a b c
  exact ⟨a, b, fun d => c _ _ (t.W.good_o _ d.e d.strong d.l)⟩

/-- Income for `../Dais/Pitch`. -/
theorem daisIncome :
    ∀ᶠ t in daytime, ∀ d : Solo.Donor t.W, d.out.Income d.l := by
  exact sage.mono fun _ h d => (h.port d).warrant.income

end Day

end OAI.NumberTheory.Langlands.LatticeModifications
