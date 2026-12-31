module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap.Tailor
public import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table.Bivouac
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier.Beat

/-! # Readings for deposition -/

@[expose] public section

noncomputable section
open Set

namespace OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table

open scoped Ac _root_.Topology
open DG Emission Exchange Borealis Pair
open Supply PIT Stereo Pair.Illum
variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit}
  {I : Type} {U : UFrame I} {f : Starlight}
  [Serre.Available.{0}] [Db.Law]

structure Sky.Forecast {T : Table g f U} (H : T.Sky) {e : Spool f U}
    (y : T.Y e) (ψ : y.hall.cat → ℂ) (a : ℝ) (Ω : Worth.Mask S)
    (r : Offset S.n K → ℂ) : Prop where
  area : ∀ b ≤ Ω, T.area b = actualArea b
  cts : ContinuousOn r (closure ↑Ω)
  reads : ∀ g ∈ closure (Ω : Set _), ∀ V ∈ 𝓝 (g, r g), ∀ ε : ℝ, 0 < ε →
    ∃ h p, H.y p ∧ H.x.v.ShiftsTo p.v h⁻¹ ∧
      ∃ v, Glacier.Beat p.k U T.G T.a T.recd T.c y.O.root T.m ψ ε v ∧
        (h, ((a * T.m.factorial : ℝ) : ℂ) * v) ∈ V

end OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table
