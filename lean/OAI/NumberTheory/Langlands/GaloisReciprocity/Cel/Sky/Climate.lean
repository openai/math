module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Atmosphere
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Slope
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Contact
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Wind
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Rain
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Sheltered.Exhaust
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Elementary.Expand

/-! Assembly. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Multiplicative
open scoped Classical NNReal ENNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
open TimeGroup ArithmeticIntersections.Packet Elementary

theorem field_of (station : Station.Theorem) (contact : Contact) (spins : Spins) : FieldTarget := by
  intro K _ _ _ _ _ _ _ _ C _ _ _ _ _ _ M B l D Y
  have all : AllWeather B l D := by
    intro X b mds ι _ _ P L Z T h E R mds' f
    apply spins f.energy
    apply Sheltered.slope
    intro I hI A n hn
    exact ((Y.clouds b mds contact hI hn).run R).shelter mds' f hn
  obtain ⟨X,b,h⟩ := expand B
  obtain ⟨mds,P,L,Z,T,⟨R⟩,mds',j,h,E,f⟩ := station X h
  exact ⟨⟨X,b,mds,P,L,Z,T,⟨R⟩,mds',j,h,E,f,all X b mds R mds' f⟩,all⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
