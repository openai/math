module

public import OAI.NumberTheory.Langlands.LatticeModifications.Calibrate
import OAI.NumberTheory.Langlands.LatticeModifications.Width.Closure
public import OAI.NumberTheory.Langlands.Light

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Compression

public theorem tunerAPI : TunerAPI := makeTunerAPI Width.nonempty

public theorem festivalAPI [ThermalAPI] [ThermalNaturalAPI] [Digit.API] [LightAPI] :
    FestivalAPI := by
  apply makeFestivalAPI
  intro R N _ w hw
  have b : Bright N w := ⟨w.prop,hw⟩
  exact ⟨b.gen, fun e => ⟨b.fiber e, (b.fiber_transfer e).toSameConstants⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications
