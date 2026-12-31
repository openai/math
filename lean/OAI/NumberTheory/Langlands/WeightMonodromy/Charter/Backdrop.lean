module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Scene
public import OAI.NumberTheory.Langlands.PlacesGalois
public import OAI.NumberTheory.Langlands.FRep.LocalHT
public import OAI.NumberTheory.Langlands.LocalWDDefs

/-! # NP local choices -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Charter

set_option autoImplicit false

abbrev forget {k W : Type} [Field k] [CharZero k] [Group W] [TopologicalSpace W]
    [WeilDegree W] (d : WD k W) : Pair k W := ⟨d.r, d.N⟩

variable {F : Type} [Field F] [NumberField F]

abbrev camp (v : FinPlace F) : Site v where
  K := v.Comp
  inc := algebraMap _ _
  bar := v.loc.bar
  gal := v.loc.galMap.toMonoidHom
  W := LocalWeil v.Comp
  send := (LocalWeil.toGalois v.Comp).toMonoidHom
  deg := WeilDegree.deg
  frob := WeilDegree.frob _

abbrev vista [PeriodRings] [LocalWDData] (p : ℕ) [Fact p.Prime] (v : FinPlace F) :
    Vista p (camp v) where
  good := FRep.LocalGeometric
  ht := FRep.localHT
  wd X := forget X.localWD
  fmap {X _} f := (X.localWDMap f).r.toLinearMap

end OAI.NumberTheory.Langlands.WeightMonodromy.Charter
