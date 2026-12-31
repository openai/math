module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Career
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Charge

/-!
# Running a career

To run a career it suffices to authenticate credentials for the costumes
of the years, give Primed records, and check countable incompleteness.
In particular this checks the revenue rates at all valid buoys.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stereo

open Filter _root_.Topology Supply PIT Anchor Almanac Emission Cuisine.Tide
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {g : Foundry B S} {s : g.Shop}
  {I J : Type} {W : I → WireSys B.N} {Y : J → WireSys B.N}
  {U : UFrame I} {V : UFrame J}

lemma Career.runs (K : Career s U W)
    (c : U.CI) (r : g.Ready) (k : ∀ᶠ i in U.f, (K.studio i).x.Key s)
    {p : K.years.Buttons} {d} (e : Primed U p d K.f K.m) :
    K.Runs := by
  refine ⟨c, r, e.age.choose_spec.sound, k, fun t _ => Eventually.of_forall fun i =>
    ⟨(K.st.s i).unit_pos .., (B.fuel S).ribbon_pos _⟩, ?_⟩
  intro t v
  obtain ⟨a, -, h⟩ := Buoy.Valid.swell v e
  refine ⟨a, h.congr' ?_⟩
  filter_upwards [k] with i hk
  exact congrArg (· * K.st.unit t.mark i) (hk.shiny.rank (t.aux i))

end OAI.NumberTheory.Langlands.LatticeModifications.Stereo
