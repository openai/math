module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Beat
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.KiteKick
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Breeze

/-! # Fee terms for override kites -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open _root_.CategoryTheory DG Emission Supply PIT

open Cache Cache.Freight

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {F : Face} {m : S.Records}
variable {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ F}

abbrev Whistle (x : Years K S) (U : UFrame I) (F : Face) (m : S.Records) :=
  Kite (x.machine m) (bill x U F m).stamp

variable {H : Heart} (a : Pole x U F m d s H) {u : Stamp (x.machine m)}
variable (k : Whistle x U F m u)

abbrev Whistle.ok : Prop := k.OpenSky (m.station U F) (x.lamp m) (bill x U F m).outer

variable (v : Grain (x.machine m).N) (t : σ → ℚ)

/-- Left term of the fee match, to override. -/
abbrev Pole.blit :=
  a.via.map (kick U (x.lamp m) (kiteRoad k) v.box (a.dial.tick t).val.box)

/-- Right term of the fee match, from override. -/
abbrev Pole.echo :=
  a.via.map (kick U (x.lamp m) (kiteRoad k).symm v.box (a.dial.tick t).val.box)

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
